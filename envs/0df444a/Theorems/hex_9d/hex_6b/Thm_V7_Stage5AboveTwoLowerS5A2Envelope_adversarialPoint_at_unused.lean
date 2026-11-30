-- Prove2me | Theorems.hex_9d.hex_6b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_adversarialPoint_at_unused
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.adversarialPoint_at_unused
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:11:02.733739+00:00
-- url     : https://prove2.me/theorems/9d6b38a7-e81f-4e38-befa-d78d2ee63c43
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: adversarial Point at unused
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the adversarial Point at unused property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L40-L51
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L40-L51

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.adversarialPoint_at_unused (data : LowerCompletionData p d T)
    {j : Fin d} (hj : j ∉ (Finset.range T).image data.sigma) :
    adversarialPoint data j = 0 := by sorry
