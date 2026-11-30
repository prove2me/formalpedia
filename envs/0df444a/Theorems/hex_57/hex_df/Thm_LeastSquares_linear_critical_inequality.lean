-- Prove2me | Theorems.hex_57.hex_df.Thm_LeastSquares_linear_critical_inequality
-- name    : LeastSquares.linear_critical_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:25.864154+00:00
-- url     : https://prove2.me/theorems/57df3332-b3d0-53c0-bcc1-d3bf4bb5ca2f
-- title:
--   Least Squares: linear critical inequality
-- statement:
--   The critical inequality is satisfied at δ_star for linear predictors.
--
--   From linear_local_gaussian_complexity_bound:
--     G_n(δ) ≤ (96 · √2) · δ · √d / √n = C₁ · δ · √d / √n
--
--   We need G_n(δ)/δ ≤ δ/(2σ), i.e., C₁ · √d / √n ≤ δ/(2σ)
--   Solving: δ ≥ 2σ · C₁ · √d / √n = δ_star
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L83-L122
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L83-L122

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_critical_inequality (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (hσ : 0 < σ)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    satisfiesCriticalInequality n σ (linear_δ_star σ d n)
      (shiftedClass (linearPredictorClass d) f_star) x := by sorry
