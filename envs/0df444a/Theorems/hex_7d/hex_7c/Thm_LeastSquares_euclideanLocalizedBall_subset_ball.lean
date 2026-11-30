-- Prove2me | Theorems.hex_7d.hex_7c.Thm_LeastSquares_euclideanLocalizedBall_subset_ball
-- name    : LeastSquares.euclideanLocalizedBall_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:29.979081+00:00
-- url     : https://prove2.me/theorems/7d7c73b9-c2cb-5b48-bdc4-47b98593503f
-- title:
--   Least Squares: euclidean Localized Ball subset ball
-- statement:
--   The euclidean localized ball is contained in a ball in ℝ^n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L385-L390
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L385-L390

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.euclideanLocalizedBall_subset_ball (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) := by sorry
