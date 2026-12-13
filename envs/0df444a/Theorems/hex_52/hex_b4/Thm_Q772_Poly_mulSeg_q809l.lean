-- Prove2me | Theorems.hex_52.hex_b4.Thm_Q772_Poly_mulSeg_q809l
-- name    : Q772.Poly.mulSeg_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:25.170719+00:00
-- url     : https://prove2.me/theorems/52b48f88-9f81-5b81-9dd0-f9cf3405fcdd
-- title:
--   Q772.Poly.mulSeg_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem mulSeg_q809l {E : Bool → State} (hR : Run E s₀) (V : Bool → Vw) (B : BitVec 64)
--       (r0 r1 r2 r3 r4 : Bool → Nat) (a0 a1 a2 a3 a4 : Bool → Nat)
--       (h : ∀ b, MulIn (V b) B (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (a0 b) (a1 b) (a2 b) (a3 b) (a4 b))
--       (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
--       (cont : ∀ W : Bool → Vw, (∀ b, MulOut (V b) (W b) B
--         (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
--           (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b))
--         (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
--           (5 * r4 b) % 2 ^ 26)
--         (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (5 * r1 b) (5 * r2 b)
--           (5 * r3 b) (5 * r4 b) % 2 ^ 26)
--         (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (5 * r1 b)
--           (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)
--         (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b)
--           (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) →
--         Reach k s₀ (fun b => mk (E b) (W b) 0x10064d4#64) Q) :
--       Reach k s₀ (fun b => mk (E b) (V b) 0x1006410#64) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Reach`, `Q772.Poly.MulIn`, `Q772.Poly.MulOut`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.mk`, `Q772.Poly.oh0`, `Q772.Poly.tt1`, `Q772.Poly.tt2`, `Q772.Poly.tt3` and `Q772.Poly.tt4` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk` and `Q772.Poly.finish_ct_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 4000000 in
theorem mulSeg_q809l {E : Bool → State} (hR : Run E s₀) (V : Bool → Vw) (B : BitVec 64)
    (r0 r1 r2 r3 r4 : Bool → Nat) (a0 a1 a2 a3 a4 : Bool → Nat)
    (h : ∀ b, MulIn (V b) B (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (a0 b) (a1 b) (a2 b) (a3 b) (a4 b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, MulOut (V b) (W b) B
      (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b))
      (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
        (5 * r4 b) % 2 ^ 26)
      (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (5 * r1 b) (5 * r2 b)
        (5 * r3 b) (5 * r4 b) % 2 ^ 26)
      (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)
      (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x10064d4#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006410#64) Q := by
  sorry

end Q772.Poly
end
