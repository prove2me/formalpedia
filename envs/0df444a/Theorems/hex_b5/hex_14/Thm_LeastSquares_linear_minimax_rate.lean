-- Prove2me | Theorems.hex_b5.hex_14.Thm_LeastSquares_linear_minimax_rate
-- name    : LeastSquares.linear_minimax_rate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:51.393773+00:00
-- url     : https://prove2.me/theorems/b51486de-1eab-5475-badd-e4b83fb44507
-- title:
--   Least Squares: linear minimax rate
-- statement:
--   Main theorem: Linear regression achieves the minimax optimal rate O(σ²d/n).
--
--   There exist constants C₁, C₂ > 0 such that with probability at least 1 - exp(-C₂·d),
--   the squared L²-error satisfies:
--     ‖f̂ - f*‖²_n ≤ C₁ · σ² · d / n
--
--   This is the **minimax optimal rate** for d-dimensional linear regression with n samples.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L323-L405
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L323-L405

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_minimax_rate (hn : 0 < n) (hd : 0 < d)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hinj : Function.Injective (designMatrixMul M.x))
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          C₁ * M.σ^2 * d / n}).toReal ≥ 1 - exp (-C₂ * d) := by sorry
