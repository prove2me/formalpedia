-- Prove2me | Theorems.hex_b4.hex_63.Thm_LeastSquares_l1LocalizedBall_zero_radius
-- name    : LeastSquares.l1LocalizedBall_zero_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:52.816622+00:00
-- url     : https://prove2.me/theorems/b4632921-1492-577d-81c4-e65e67963b5f
-- title:
--   Least Squares: l1 Localized Ball zero radius
-- statement:
--   B_n(0) contains only functions with zero empirical norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L120-L125
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L120-L125

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_zero_radius {d : ℕ} {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {h : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh : h ∈ l1LocalizedBall d R 0 θ_star x) :
    empiricalNorm n (fun i => h (x i)) = 0 := by sorry
