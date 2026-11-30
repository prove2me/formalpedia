-- Prove2me | Theorems.hex_b3.hex_1a.Thm_LeastSquares_zero_mem_l1LocalizedBall
-- name    : LeastSquares.zero_mem_l1LocalizedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:37.951428+00:00
-- url     : https://prove2.me/theorems/b31a398e-6770-5804-a883-efda8326a0cc
-- title:
--   Least Squares: zero mem l1 Localized Ball
-- statement:
--   Zero function is in B_n(δ) when θ* ∈ B₁^d(R) and δ ≥ 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L58-L65
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L58-L65

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.zero_mem_l1LocalizedBall (d : ℕ) {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ l1LocalizedBall d R δ θ_star x := by sorry
