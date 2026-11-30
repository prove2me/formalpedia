-- Prove2me | Theorems.hex_b7.hex_4f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_phi_signed_invariant
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_phi_signed_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:06:45.652108+00:00
-- url     : https://prove2.me/theorems/b74f93b2-c18c-50d7-95e7-a4b624df01f3
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel phi signed invariant
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the repair Kernel phi signed invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L70-L76
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L70-L76

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_phi_signed_invariant {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (Q Qdual : Point d → Point d), SignedLpSymmetry p Q Qdual →
      ∀ x, (repairKernel p d).phi (Q x) = (repairKernel p d).phi x := by sorry
