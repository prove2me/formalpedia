-- Prove2me | Theorems.hex_87.hex_d6.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_injective
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpColumnIndex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:00:56.846508+00:00
-- url     : https://prove2.me/theorems/87d6e911-d839-4ded-a474-c4f0a7161c1b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Column Index injective
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the signed Lp Column Index injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L129-L140
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L129-L140

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpColumnIndex_injective {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Injective (signedLpColumnIndex hp Q Qdual hsym) := by sorry
