-- Prove2me | Theorems.hex_a5.hex_08.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpNorm_all
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpNorm_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:04:55.525803+00:00
-- url     : https://prove2.me/theorems/a5080dc5-f3f7-4077-945d-ed526ceff947
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Symmetry lp Norm all
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the signed Lp Symmetry lp Norm all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L235-L239
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L235-L239

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpNorm_all {p r : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x : Point d) : O3.lpNorm r (Q x) = O3.lpNorm r x := by sorry
