-- Prove2me | Theorems.hex_ba.hex_22.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_smoothingCost_signed_change
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.smoothingCost_signed_change
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:06:21.036485+00:00
-- url     : https://prove2.me/theorems/ba221bd6-0281-5426-acb1-ceaaec92ceaf
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: smoothing Cost signed change
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the smoothing Cost signed change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L35-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L35-L48

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.smoothingCost_signed_change {p r theta chi : ℝ} (hp : 2 < p)
    (hr : r ≠ 0) (kernel : SmoothingKernelData p d)
    (hphi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) {Q Qdual : Point d → Point d}
    (hsym : SignedLpSymmetry p Q Qdual) (x v : Point d) :
    smoothingCost kernel chi (fun z ↦ ell (Q z)) x v =
    smoothingCost kernel chi ell (Q x) (Q v) := by sorry
