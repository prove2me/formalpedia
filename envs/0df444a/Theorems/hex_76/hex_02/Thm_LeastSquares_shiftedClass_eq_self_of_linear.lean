-- Prove2me | Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear
-- name    : LeastSquares.shiftedClass_eq_self_of_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:58.217455+00:00
-- url     : https://prove2.me/theorems/76022a3b-721c-5122-a848-4423cd109500
-- title:
--   Least Squares: shifted Class eq self of linear
-- statement:
--   For a linear predictor f*, the shifted class equals the original class
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L95-L111
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L95-L111

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.shiftedClass_eq_self_of_linear {f_star : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    shiftedClass (linearPredictorClass d) f_star = linearPredictorClass d := by sorry
