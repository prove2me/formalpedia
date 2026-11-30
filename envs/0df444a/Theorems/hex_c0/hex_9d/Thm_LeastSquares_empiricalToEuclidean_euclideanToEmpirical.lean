-- Prove2me | Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
-- name    : LeastSquares.empiricalToEuclidean_euclideanToEmpirical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:12.188781+00:00
-- url     : https://prove2.me/theorems/c09d3468-1976-5768-87b6-ea1ef20f26fd
-- title:
--   Least Squares: empirical To Euclidean euclidean To Empirical
-- statement:
--   The Least Squares construction uses the empirical To Euclidean euclidean To Empirical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L59-L61
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L59-L61

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalToEuclidean_euclideanToEmpirical (v : EuclideanSpace ℝ (Fin n)) :
    empiricalToEuclidean n (euclideanToEmpirical n v) = v := by sorry
