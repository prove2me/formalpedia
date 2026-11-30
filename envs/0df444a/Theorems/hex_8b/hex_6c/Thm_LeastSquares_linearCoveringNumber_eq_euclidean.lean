-- Prove2me | Theorems.hex_8b.hex_6c.Thm_LeastSquares_linearCoveringNumber_eq_euclidean
-- name    : LeastSquares.linearCoveringNumber_eq_euclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:12.824177+00:00
-- url     : https://prove2.me/theorems/8b6c7a5f-9063-510a-bf5b-937c2e8268db
-- title:
--   Least Squares: linear Covering Number eq euclidean
-- statement:
--   Covering number in empirical norm equals covering number in Euclidean norm with scaled radius
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L205-L281
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L205-L281

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearCoveringNumber_eq_euclidean (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ} :
    linearCoveringNumber n d s δ x =
    coveringNumber (s * Real.sqrt n) (euclideanLocalizedBall n d δ x) := by sorry
