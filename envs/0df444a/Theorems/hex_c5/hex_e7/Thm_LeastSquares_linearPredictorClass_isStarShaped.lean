-- Prove2me | Theorems.hex_c5.hex_e7.Thm_LeastSquares_linearPredictorClass_isStarShaped
-- name    : LeastSquares.linearPredictorClass_isStarShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:53.241545+00:00
-- url     : https://prove2.me/theorems/c5e7ce78-d115-5cac-921f-1c985d30f3ec
-- title:
--   Least Squares: linear Predictor Class is Star Shaped
-- statement:
--   The linear predictor class is star-shaped (closed under [0,1] scaling with 0 ∈ F)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L114-L118
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L114-L118

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearPredictorClass_isStarShaped : IsStarShaped (linearPredictorClass d) := by sorry
