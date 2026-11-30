-- Prove2me | Theorems.hex_6f.hex_8d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizerDistance_range
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.minimizerDistance_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:13:39.977352+00:00
-- url     : https://prove2.me/theorems/6f8d7671-b4ca-5761-bfd9-0a5d61013b66
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: minimizer Distance range
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the minimizer Distance range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L282-L319
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L282-L319

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.minimizerDistance_range (data : LowerObjectiveData p d T)
    (hp : 2 < p) (hassum : LowerObjectiveAssumptions data) :
    (1 / 4 : ℝ) < minimizerDistance p data.completedOracle data.x0 ∧
      minimizerDistance p data.completedOracle data.x0 < 4 := by sorry
