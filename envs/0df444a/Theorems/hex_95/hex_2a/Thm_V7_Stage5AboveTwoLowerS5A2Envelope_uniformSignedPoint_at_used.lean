-- Prove2me | Theorems.hex_95.hex_2a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_uniformSignedPoint_at_used
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.uniformSignedPoint_at_used
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:09:10.312961+00:00
-- url     : https://prove2.me/theorems/952a7781-e13e-58f4-8029-f2fd88b3b05e
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: uniform Signed Point at used
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the uniform Signed Point at used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L14-L29
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L14-L29

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.uniformSignedPoint_at_used (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t)
    {i : ℕ} (hi : i < T) (a : ℝ) :
    uniformSignedPoint data a (data.sigma i) = a * data.xi i := by sorry
