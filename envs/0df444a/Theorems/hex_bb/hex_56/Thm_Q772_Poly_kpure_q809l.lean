-- Prove2me | Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
-- name    : Q772.Poly.kpure_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:24.903735+00:00
-- url     : https://prove2.me/theorems/bb56e975-c75c-53b6-92f3-25e7a51462a6
-- title:
--   Q772.Poly.kpure_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem kpure_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
--       (pcv pc' : BitVec 64) (o : Nat) (i : Instr)
--       (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
--       (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
--       (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
--       (hi : i ≠ .system false 0#16 := by decide)
--       (hcov : isDitCovered i = true := by rfl)
--       (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
--       (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
--         intro b h; first | exact h | (subst_vars; exact h)) :
--       Reach k s₀ (fun b => mk (E b) (V b) pcv) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw` and `Q772.Poly.mk` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.kblk_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q794N.epi5_q809l`, `Q794N.exit512_q809l`, `Q794N.kmi_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.path512_q809l` and `Q794N.setup512_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kpure_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  sorry

end Q772.Poly
end
