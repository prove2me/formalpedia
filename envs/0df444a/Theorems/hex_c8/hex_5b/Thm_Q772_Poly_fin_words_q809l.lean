-- Prove2me | Theorems.hex_c8.hex_5b.Thm_Q772_Poly_fin_words_q809l
-- name    : Q772.Poly.fin_words_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:57.078+00:00
-- url     : https://prove2.me/theorems/c85b0c3f-9b9b-590f-be72-2130a9cfb4f8
-- title:
--   Q772.Poly.fin_words_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem fin_words_q809l (h0 h1 h2 h3 h4 k0 k1 k2 k3 : BitVec 32)
--       (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x46 x48 x50 x52 x53 : BitVec 32)
--       (x45 x47 x49 x51 : BitVec 64) (C : Bool)
--       (e1 : x1 = h1 + h0 >>> 26)
--       (e2 : x2 = h0 &&& m26)
--       (e3 : x3 = h2 + x1 >>> 26)
--       (e4 : x4 = x1 &&& m26)
--       (e5 : x5 = h3 + x3 >>> 26)
--       (e6 : x6 = x3 &&& m26)
--       (e7 : x7 = h4 + x5 >>> 26)
--       (e8 : x8 = x5 &&& m26)
--       (e9 : x9 = x7 >>> 26)
--       (e10 : x10 = x7 ||| 0xfc000000#32)
--       (e11 : x11 = x9 + x9 <<< 2)
--       (e12 : x12 = x11 + x2)
--       (e13 : x13 = x12 &&& m26)
--       (e14 : x14 = x4 + x12 >>> 26)
--       (e15 : x15 = x13 + 5#32)
--       (e16 : x16 = x14 + x15 >>> 26)
--       (e17 : x17 = x6 + x16 >>> 26)
--       (e18 : x18 = x8 + x17 >>> 26)
--       (e19 : x19 = x10 + x18 >>> 26)
--       (e20 : x20 = x19 >>> 31)
--       (e21 : x21 = x19.sshiftRight 31)
--       (e22 : x22 = x20 - 1#32)
--       (e23 : x23 = x21 &&& x14)
--       (e24 : x24 = x21 &&& x6)
--       (e25 : x25 = x22 &&& m26)
--       (e26 : x26 = x21 &&& x13)
--       (e27 : x27 = x21 &&& x8)
--       (e28 : x28 = x25 &&& x16)
--       (e29 : x29 = x25 &&& x17)
--       (e30 : x30 = x25 &&& x15)
--       (e31 : x31 = x25 &&& x18)
--       (e32 : x32 = x24 ||| x29)
--       (e33 : x33 = x23 ||| x28)
--       (e34 : x34 = x7 &&& x21)
--       (e35 : x35 = x26 ||| x30)
--       (e36 : x36 = x32 >>> 12)
--       (e37 : x37 = x27 ||| x31)
--       (e38 : x38 = x33 >>> 6)
--       (e39 : x39 = x22 &&& x19)
--       (e40 : x40 = x35 ||| x33 <<< 26)
--       (e41 : x41 = x36 ||| x37 <<< 14)
--       (e42 : x42 = x38 ||| x32 <<< 20)
--       (e43 : x43 = x34 &&& m26)
--       (e44 : x44 = x40 + k0)
--       (e46 : x46 = x37 >>> 18)
--       (e48 : x48 = x39 ||| x43)
--       (e50 : x50 = x46 ||| x48 <<< 8)
--       (eC : C = decide (2 ^ 32 ≤ x40.toNat + k0.toNat))
--       (e45 : x45 = zx x41 + zx k2)
--       (e47 : x47 = zx x42 + zx k1 + (if C then 1#64 else 0#64))
--       (e49 : x49 = x45 + x47 >>> 32)
--       (e51 : x51 = x49 >>> 32)
--       (e52 : x52 = x50 + k3)
--       (e53 : x53 = x52 + lo32 x51)
--       (b0 : h0.toNat < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (b1 : h1.toNat < 2 ^ 26) (b2 : h2.toNat < 2 ^ 26)
--       (b3 : h3.toNat < 2 ^ 26) (b4 : h4.toNat < 2 ^ 26) :
--       let N := (h0.toNat + 2 ^ 26 * h1.toNat + 2 ^ 52 * h2.toNat + 2 ^ 78 * h3.toNat
--           + 2 ^ 104 * h4.toNat) % (2 ^ 130 - 5)
--         + (k0.toNat + 2 ^ 32 * k1.toNat + 2 ^ 64 * k2.toNat + 2 ^ 96 * k3.toNat)
--       x44.toNat = N % 2 ^ 32 ∧ (lo32 x47).toNat = N / 2 ^ 32 % 2 ^ 32 ∧
--         (lo32 x49).toNat = N / 2 ^ 64 % 2 ^ 32 ∧ x53.toNat = N / 2 ^ 96 % 2 ^ 32
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.lo32`, `Q772.Poly.m26` and `Q772.Poly.zx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q772.Poly.finTail_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

namespace Q772.Poly

theorem fin_words_q809l (h0 h1 h2 h3 h4 k0 k1 k2 k3 : BitVec 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x46 x48 x50 x52 x53 : BitVec 32)
    (x45 x47 x49 x51 : BitVec 64) (C : Bool)
    (e1 : x1 = h1 + h0 >>> 26)
    (e2 : x2 = h0 &&& m26)
    (e3 : x3 = h2 + x1 >>> 26)
    (e4 : x4 = x1 &&& m26)
    (e5 : x5 = h3 + x3 >>> 26)
    (e6 : x6 = x3 &&& m26)
    (e7 : x7 = h4 + x5 >>> 26)
    (e8 : x8 = x5 &&& m26)
    (e9 : x9 = x7 >>> 26)
    (e10 : x10 = x7 ||| 0xfc000000#32)
    (e11 : x11 = x9 + x9 <<< 2)
    (e12 : x12 = x11 + x2)
    (e13 : x13 = x12 &&& m26)
    (e14 : x14 = x4 + x12 >>> 26)
    (e15 : x15 = x13 + 5#32)
    (e16 : x16 = x14 + x15 >>> 26)
    (e17 : x17 = x6 + x16 >>> 26)
    (e18 : x18 = x8 + x17 >>> 26)
    (e19 : x19 = x10 + x18 >>> 26)
    (e20 : x20 = x19 >>> 31)
    (e21 : x21 = x19.sshiftRight 31)
    (e22 : x22 = x20 - 1#32)
    (e23 : x23 = x21 &&& x14)
    (e24 : x24 = x21 &&& x6)
    (e25 : x25 = x22 &&& m26)
    (e26 : x26 = x21 &&& x13)
    (e27 : x27 = x21 &&& x8)
    (e28 : x28 = x25 &&& x16)
    (e29 : x29 = x25 &&& x17)
    (e30 : x30 = x25 &&& x15)
    (e31 : x31 = x25 &&& x18)
    (e32 : x32 = x24 ||| x29)
    (e33 : x33 = x23 ||| x28)
    (e34 : x34 = x7 &&& x21)
    (e35 : x35 = x26 ||| x30)
    (e36 : x36 = x32 >>> 12)
    (e37 : x37 = x27 ||| x31)
    (e38 : x38 = x33 >>> 6)
    (e39 : x39 = x22 &&& x19)
    (e40 : x40 = x35 ||| x33 <<< 26)
    (e41 : x41 = x36 ||| x37 <<< 14)
    (e42 : x42 = x38 ||| x32 <<< 20)
    (e43 : x43 = x34 &&& m26)
    (e44 : x44 = x40 + k0)
    (e46 : x46 = x37 >>> 18)
    (e48 : x48 = x39 ||| x43)
    (e50 : x50 = x46 ||| x48 <<< 8)
    (eC : C = decide (2 ^ 32 ≤ x40.toNat + k0.toNat))
    (e45 : x45 = zx x41 + zx k2)
    (e47 : x47 = zx x42 + zx k1 + (if C then 1#64 else 0#64))
    (e49 : x49 = x45 + x47 >>> 32)
    (e51 : x51 = x49 >>> 32)
    (e52 : x52 = x50 + k3)
    (e53 : x53 = x52 + lo32 x51)
    (b0 : h0.toNat < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (b1 : h1.toNat < 2 ^ 26) (b2 : h2.toNat < 2 ^ 26)
    (b3 : h3.toNat < 2 ^ 26) (b4 : h4.toNat < 2 ^ 26) :
    let N := (h0.toNat + 2 ^ 26 * h1.toNat + 2 ^ 52 * h2.toNat + 2 ^ 78 * h3.toNat
        + 2 ^ 104 * h4.toNat) % (2 ^ 130 - 5)
      + (k0.toNat + 2 ^ 32 * k1.toNat + 2 ^ 64 * k2.toNat + 2 ^ 96 * k3.toNat)
    x44.toNat = N % 2 ^ 32 ∧ (lo32 x47).toNat = N / 2 ^ 32 % 2 ^ 32 ∧
      (lo32 x49).toNat = N / 2 ^ 64 % 2 ^ 32 ∧ x53.toNat = N / 2 ^ 96 % 2 ^ 32 := by
  sorry

end Q772.Poly
end
