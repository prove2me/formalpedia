-- Prove2me | Theorems.hex_a4.hex_9d.Thm_Q794N_kldpD_q809l
-- name    : Q794N.kldpD_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:01.881921+00:00
-- url     : https://prove2.me/theorems/a49d3b89-38aa-5bdd-bffa-0051b6862072
-- title:
--   Q794N.kldpD_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem kldpD_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
--       (pcv pc' : BitVec 64) (o : Nat) (t1 t2 : BitVec 5) (off ea : BitVec 64)
--       (hdec : decode (word o) = some (.ldpSimd .D64 t1 t2 (.Offset .sp off)))
--       (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
--       (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
--       (h : Reach k s₀ (fun b => mk (E b) (setVr (setVr (V b) t1 (((V b).m.read64 ea).zeroExtend 128)) t2
--         (((V b).m.read64 (ea + 8#64)).zeroExtend 128)) pc') Q)
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (hpc : pc' = pcv + 4#64 := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
--       Reach k s₀ (fun b => mk (E b) (V b) pcv) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.mk` and `Q772.Poly.setVr` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q794N.exit512_q809l` of this split imports it.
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

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kldpD_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t1 t2 : BitVec 5) (off ea : BitVec 64)
    (hdec : decode (word o) = some (.ldpSimd .D64 t1 t2 (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (h : Reach k s₀ (fun b => mk (E b) (setVr (setVr (V b) t1 (((V b).m.read64 ea).zeroExtend 128)) t2
      (((V b).m.read64 (ea + 8#64)).zeroExtend 128)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  sorry

end Q794N
end
