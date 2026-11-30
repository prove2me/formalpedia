-- Prove2me | Theorems.hex_69.hex_f8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_real_sum_range_id
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.real_sum_range_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:13:13.845847+00:00
-- url     : https://prove2.me/theorems/69f8869a-bbef-579f-8afe-ff9908928f65
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: real sum range id
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the real sum range id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L114-L127
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L114-L127

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.real_sum_range_id (T : ℕ) :
    (Finset.range T).sum (fun i => (i : ℝ)) = (T : ℝ) * (T - 1 : ℕ) / 2 := by sorry
