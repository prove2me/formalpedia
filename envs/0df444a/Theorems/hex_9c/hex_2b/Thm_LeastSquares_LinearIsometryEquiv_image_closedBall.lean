-- Prove2me | Theorems.hex_9c.hex_2b.Thm_LeastSquares_LinearIsometryEquiv_image_closedBall
-- name    : LeastSquares.LinearIsometryEquiv.image_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:28.307925+00:00
-- url     : https://prove2.me/theorems/9c2b4593-c4df-5d42-976d-8fdf58a5c552
-- title:
--   Linear Isometry Equiv: image closed Ball
-- statement:
--   Linear isometry equivalence preserves closed balls
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L441-L456
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L441-L456

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.LinearIsometryEquiv.image_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (r : ℝ) :
    e '' (Metric.closedBall 0 r) = Metric.closedBall 0 r := by sorry
