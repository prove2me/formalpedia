-- Prove2me | Theorems.hex_6d.hex_08.Thm_LeastSquares_shiftedClass_eq_l1ShiftedClass
-- name    : LeastSquares.shiftedClass_eq_l1ShiftedClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:50.952948+00:00
-- url     : https://prove2.me/theorems/6d081cfb-c81d-5493-9c42-60ab2900513b
-- title:
--   Least Squares: shifted Class eq l1 Shifted Class
-- statement:
--   The shifted class equals the standard shiftedClass when f* is a linear predictor in F
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L102-L123
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L102-L123

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.shiftedClass_eq_l1ShiftedClass {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} :
    shiftedClass (l1PredictorClass d R) (fun x => @inner ℝ _ _ θ_star x) =
    l1ShiftedClass d R θ_star := by sorry
