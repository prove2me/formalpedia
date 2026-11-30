-- Prove2me | Theorems.hex_5f.hex_a2.Thm_LeastSquares_linear_minimax_rate_explicit
-- name    : LeastSquares.linear_minimax_rate_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:53.324152+00:00
-- url     : https://prove2.me/theorems/5fa2eec8-63e0-5a71-b795-0c860f229a34
-- title:
--   Least Squares: linear minimax rate explicit
-- statement:
--   Explicit form of the minimax rate with the concrete constant structure.
--   This form shows explicitly how the bound scales with the problem parameters.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L409-L448
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L409-L448

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_minimax_rate_explicit (hn : 0 < n) (hd : 0 < d)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hinj : Function.Injective (designMatrixMul M.x))
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * (linear_δ_star M.σ d n)^2}).toReal ≥
      1 - exp (-n * (linear_δ_star M.σ d n)^2 / (2 * M.σ^2)) := by sorry
