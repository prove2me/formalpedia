-- Prove2me | Theorems.hex_7e.hex_34.Thm_LeastSquares_neg_mem_linearPredictorClass
-- name    : LeastSquares.neg_mem_linearPredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:01.909132+00:00
-- url     : https://prove2.me/theorems/7e34f735-06aa-5e5a-810c-24d086e99897
-- title:
--   Least Squares: neg mem linear Predictor Class
-- statement:
--   Linear predictors are closed under negation
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L74-L79
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L74-L79

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.neg_mem_linearPredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : f ∈ linearPredictorClass d) :
    -f ∈ linearPredictorClass d := by sorry
