-- Prove2me | Theorems.hex_c4.hex_0c.Thm_LeastSquares_empiricalNorm_linear_sq
-- name    : LeastSquares.empiricalNorm_linear_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:28.607154+00:00
-- url     : https://prove2.me/theorems/c40c0fef-4563-5efd-a1eb-8de25c29dfa3
-- title:
--   Least Squares: empirical Norm linear sq
-- statement:
--   The squared empirical norm of a linear predictor equals (1/n)‖Xθ‖₂²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L75-L86
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L75-L86

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalNorm_linear_sq (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)))^2 =
    (n : ℝ)⁻¹ * ‖designMatrixMul x θ‖^2 := by sorry
