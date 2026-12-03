//
// An upgraded 32-bit novel educational block cipher with key-generated round programs,
// key whitening, Strict Avalanche Criterion (SAC) filtering, and both
// differential and linear cryptanalysis benchmarks.
//
// Run: go run toycipher_v2.go
package main

import (
        "crypto/sha256"
        "encoding/binary"
        "fmt"
        "math"
        "math/bits"
)

// ---------------------------------------------------------------------------
// 1. Key-seeded random stream (SHA-256 in counter mode)
// ---------------------------------------------------------------------------

type stream struct {
        key     []byte
        counter uint64
        buf     []byte
}

func newStream(key []byte) *stream { return &stream{key: key} }

func (s *stream) nextByte() byte {
        if len(s.buf) == 0 {
                var c [8]byte
                binary.BigEndian.PutUint64(c[:], s.counter)
                h := sha256.New()
                h.Write(s.key)
                h.Write(c[:])
                s.buf = h.Sum(nil)
                s.counter++
        }
        b := s.buf[0]
        s.buf = s.buf[1:]
        return b
}

func (s *stream) intn(n int) int {
        limit := 256 - 256%n
        for {
                b := int(s.nextByte())
                if b < limit {
                        return b % n
                }
        }
}

func (s *stream) u32() uint32 {
        return uint32(s.nextByte())<<24 |
                uint32(s.nextByte())<<16 |
                uint32(s.nextByte())<<8 |
                uint32(s.nextByte())
}

// ---------------------------------------------------------------------------
// 2. Instruction set: bijections on 32-bit values
// ---------------------------------------------------------------------------

type OpKind int

const (
        OpXor      OpKind = iota // x ^ c
        OpAdd                    // x + c  (mod 2^32)
        OpRot                    // rotate left by k
        OpMul                    // x * c  (mod 2^32), c odd
        OpXorShift               // x ^ (x >> k)
        OpSbox                   // apply 4-bit S-box to each of the 8 nibbles
        numOps
)

type Op struct {
        Kind OpKind
        Arg  uint32
        Inv  uint32 // modular inverse of Arg (used by OpMul)
}

// PRESENT's 4-bit S-box
var sbox = [16]uint32{0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2}
var invSbox [16]uint32

func init() {
        for i, v := range sbox {
                invSbox[v] = uint32(i)
        }
}

func subNibbles(x uint32, table *[16]uint32) uint32 {
        var out uint32
        for i := 0; i < 32; i += 4 {
                out |= table[(x>>i)&0xF] << i
        }
        return out
}

// mulInverse finds a^-1 mod 2^32 for odd a using Newton's iteration.
func mulInverse(a uint32) uint32 {
        inv := a // 3 bits accurate; 5 iterations yield 32+ bits
        for i := 0; i < 5; i++ {
                inv *= 2 - a*inv
        }
        return inv
}

func (o Op) apply(x uint32) uint32 {
        switch o.Kind {
        case OpXor:
                return x ^ o.Arg
        case OpAdd:
                return x + o.Arg
        case OpRot:
                return bits.RotateLeft32(x, int(o.Arg))
        case OpMul:
                return x * o.Arg
        case OpXorShift:
                return x ^ (x >> o.Arg)
        case OpSbox:
                return subNibbles(x, &sbox)
        }
        panic("unknown op")
}

func (o Op) invert(y uint32) uint32 {
        switch o.Kind {
        case OpXor:
                return y ^ o.Arg
        case OpAdd:
                return y - o.Arg
        case OpRot:
                return bits.RotateLeft32(y, -int(o.Arg))
        case OpMul:
                return y * o.Inv
        case OpXorShift:
                x := y
                for i := 0; i < 32; i += int(o.Arg) {
                        x = y ^ (x >> o.Arg)
                }
                return x
        case OpSbox:
                return subNibbles(y, &invSbox)
        }
        panic("unknown op")
}

func (o Op) String() string {
        switch o.Kind {
        case OpXor:
                return fmt.Sprintf("XOR   %08x", o.Arg)
        case OpAdd:
                return fmt.Sprintf("ADD   %08x", o.Arg)
        case OpRot:
                return fmt.Sprintf("ROTL  %d", o.Arg)
        case OpMul:
                return fmt.Sprintf("MUL   %08x", o.Arg)
        case OpXorShift:
                return fmt.Sprintf("XSHR  %d", o.Arg)
        case OpSbox:
                return "SBOX"
        }
        return "?"
}

// ---------------------------------------------------------------------------
// 3. Programs: generation, SAC weak-program filter, execution
// ---------------------------------------------------------------------------

type Program []Op

func (p Program) run(x uint32) uint32 {
        for _, op := range p {
                x = op.apply(x)
        }
        return x
}

func (p Program) runInverse(y uint32) uint32 {
        for i := len(p) - 1; i >= 0; i-- {
                y = p[i].invert(y)
        }
        return y
}

func randomOp(s *stream) Op {
        kind := OpKind(s.intn(int(numOps)))
        switch kind {
        case OpXor, OpAdd:
                return Op{Kind: kind, Arg: s.u32()}
        case OpRot, OpXorShift:
                return Op{Kind: kind, Arg: uint32(s.intn(31) + 1)} // shift 1..31
        case OpMul:
                c := s.u32() | 1 // force odd
                return Op{Kind: kind, Arg: c, Inv: mulInverse(c)}
        default:
                return Op{Kind: OpSbox}
        }
}

// acceptable enforces structural diversity and Strict Avalanche Criterion (SAC)
// bounds across 128 diverse test vectors.
func acceptable(p Program) bool {
        sboxes, diffusion := 0, 0
        for _, op := range p {
                switch op.Kind {
                case OpSbox:
                        sboxes++
                case OpRot, OpMul, OpXorShift:
                        diffusion++
                }
        }
        if sboxes < 3 || diffusion < 3 {
                return false
        }

        const samples = 128
        for bit := 0; bit < 32; bit++ {
                total := 0
                for i := 0; i < samples; i++ {
                        // Golden ratio Weyl sequence for uniform distribution
                        in := uint32(i)*0x9E3779B9 + 0x12345678
                        total += bits.OnesCount32(p.run(in) ^ p.run(in^(1<<bit)))
                }
                avg := float64(total) / samples
                // Ideal avalanche for 32-bit is 16.0; reject weak or overly biased programs
                if avg < 13.5 || avg > 18.5 {
                        return false
                }
        }
        return true
}

func generateProgram(s *stream, length int) Program {
        for {
                p := make(Program, length)
                for i := range p {
                        p[i] = randomOp(s)
                }
                if acceptable(p) {
                        return p
                }
        }
}

// ---------------------------------------------------------------------------
// 4. Fixed core layer (32-bit PRESENT-style bit permutation)
// ---------------------------------------------------------------------------

// permPos maps bit i to (8*i) mod 31; bit 31 remains fixed.
func permPos(i int) int {
        if i == 31 {
                return 31
        }
        return (8 * i) % 31
}

func permuteBits(x uint32) uint32 {
        var out uint32
        for i := 0; i < 32; i++ {
                out |= ((x >> i) & 1) << permPos(i)
        }
        return out
}

func unpermuteBits(y uint32) uint32 {
        var out uint32
        for i := 0; i < 32; i++ {
                out |= ((y >> permPos(i)) & 1) << i
        }
        return out
}

func fixedLayer(x uint32) uint32 { return permuteBits(subNibbles(x, &sbox)) }
func invFixedLayer(y uint32) uint32 {
        return subNibbles(unpermuteBits(y), &invSbox)
}

// ---------------------------------------------------------------------------
// 5. The cipher (with Key Whitening and variable-length rounds)
// ---------------------------------------------------------------------------

const (
        rounds        = 8
        baseProgLen   = 8
        progLenJitter = 5 // program lengths vary from 8 to 12 ops
)

type Cipher struct {
        whiteningIn  uint32
        whiteningOut uint32
        programs     []Program
}

func NewCipher(key []byte) *Cipher {
        s := newStream(key)
        c := &Cipher{
                whiteningIn:  s.u32(),
                whiteningOut: s.u32(),
        }
        for r := 0; r < rounds; r++ {
                length := baseProgLen + s.intn(progLenJitter)
                c.programs = append(c.programs, generateProgram(s, length))
        }
        return c
}

func (c *Cipher) Encrypt(x uint32) uint32 {
        x ^= c.whiteningIn
        for _, p := range c.programs {
                x = fixedLayer(p.run(x))
        }
        return x ^ c.whiteningOut
}

func (c *Cipher) Decrypt(y uint32) uint32 {
        y ^= c.whiteningOut
        for i := len(c.programs) - 1; i >= 0; i-- {
                y = c.programs[i].runInverse(invFixedLayer(y))
        }
        return y ^ c.whiteningIn
}

// ---------------------------------------------------------------------------
// 6. Cryptanalytic Measurements (Sampled for 32-bit space)
// ---------------------------------------------------------------------------

// verifyRandomBijection tests Decrypt(Encrypt(x)) == x on N random inputs.
func verifyRandomBijection(c *Cipher, samples int) bool {
        for i := 0; i < samples; i++ {
                x := uint32(i)*0x9E3779B9 ^ 0xA5A5A5A5
                if c.Decrypt(c.Encrypt(x)) != x {
                        return false
                }
        }
        return true
}

// avalanche measures average output bit flips across sampled plaintexts.
func avalanche(c *Cipher, samples int) float64 {
        total, n := 0, 0
        for i := 0; i < samples; i++ {
                x := uint32(i) * 0x9E3779B9
                for b := 0; b < 32; b++ {
                        total += bits.OnesCount32(c.Encrypt(x) ^ c.Encrypt(x^(1<<b)))
                        n++
                }
        }
        return float64(total) / float64(n)
}

// bestDifferential estimates max differential probability over sampled pairs.
func bestDifferential(c *Cipher, diffs []uint32, samples int) float64 {
        best := 0
        for _, d := range diffs {
                counts := make(map[uint32]int, samples)
                for i := 0; i < samples; i++ {
                        x := uint32(i)*0x9E3779B9 + 0xDEADBEEF
                        outDiff := c.Encrypt(x) ^ c.Encrypt(x^d)
                        counts[outDiff]++
                        if counts[outDiff] > best {
                                best = counts[outDiff]
                        }
                }
        }
        return float64(best) / float64(samples)
}

// bestLinearBias estimates the maximum linear approximation bias |P(in·maskIn == out·maskOut) - 0.5|.
// Ideal bias is near 0.
func bestLinearBias(c *Cipher, masks []uint32, samples int) float64 {
        bestBias := 0.0
        for _, mIn := range masks {
                for _, mOut := range masks {
                        matches := 0
                        for i := 0; i < samples; i++ {
                                x := uint32(i)*0x9E3779B9 + 0x13579BDF
                                y := c.Encrypt(x)
                                inParity := bits.OnesCount32(x&mIn) & 1
                                outParity := bits.OnesCount32(y&mOut) & 1
                                if inParity == outParity {
                                        matches++
                                }
                        }
                        bias := math.Abs(float64(matches)/float64(samples) - 0.5)
                        if bias > bestBias {
                                bestBias = bias
                        }
                }
        }
        return bestBias
}

// ---------------------------------------------------------------------------
// 7. Demo
// ---------------------------------------------------------------------------

func main() {
        key := []byte("upgraded-key-2026")
        c := NewCipher(key)

        fmt.Printf("Whitening Keys: In=%08x, Out=%08x\n", c.whiteningIn, c.whiteningOut)
        for r, p := range c.programs {
                fmt.Printf("  round %d (len %d):\n", r+1, len(p))
                for _, op := range p {
                        fmt.Printf("    %s\n", op)
                }
        }

        pt := uint32(0xDEADBEEF)
        ct := c.Encrypt(pt)
        fmt.Printf("\nplaintext  %08x\nciphertext %08x\ndecrypted  %08x\n", pt, ct, c.Decrypt(ct))
        fmt.Println("bijection holds for 100,000 samples:", verifyRandomBijection(c, 100000))
        fmt.Printf("avalanche (ideal ~16.0): %.2f\n", avalanche(c, 2000))

        // Test vectors for differential & linear cryptanalysis
        var testMasks []uint32
        for b := 0; b < 32; b += 2 {
                testMasks = append(testMasks, 1<<b)
        }
        testMasks = append(testMasks, 0x00000003, 0x01010101, 0x80000001, 0xF0F0F0F0)

        const cryptoSamples = 16384
        fmt.Printf("\nCryptanalysis metrics across 5 keys (%d samples):\n", cryptoSamples)
        for k := 0; k < 5; k++ {
                ck := NewCipher([]byte(fmt.Sprintf("key-%d", k)))
                diffProb := bestDifferential(ck, testMasks, cryptoSamples)
                linBias := bestLinearBias(ck, testMasks, cryptoSamples)
                fmt.Printf("  key-%d -> max diff prob: %.6f | max linear bias: %.6f\n", k, diffProb, linBias)
        }
}