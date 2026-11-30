-- Prove2me | Theorems.hex_d5.hex_6d.Thm_LeastSquares_sub_mem_linearPredictorClass
-- name    : LeastSquares.sub_mem_linearPredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:20.121895+00:00
-- url     : https://prove2.me/theorems/d56dab46-a4a2-5965-bc78-7a6aa91e263f
-- title:
--   Least Squares: sub mem linear Predictor Class
-- statement:
--   Linear predictors are closed under subtraction
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L82-L87
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L82-L87

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.sub_mem_linearPredictorClass {f g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : f ∈ linearPredictorClass d) (hg : g ∈ linearPredictorClass d) :
    f - g ∈ linearPredictorClass d := by sorry
