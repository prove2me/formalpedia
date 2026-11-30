-- Prove2me | Theorems.hex_64.hex_0a.Thm_LeastSquares_linear_empiricalSphere_nonempty_rank
-- name    : LeastSquares.linear_empiricalSphere_nonempty_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:47.64689+00:00
-- url     : https://prove2.me/theorems/640ab823-884c-5336-a62d-e11883f8f532
-- title:
--   Least Squares: linear empirical Sphere nonempty rank
-- statement:
--   The empirical sphere at any positive radius is nonempty for linear predictors
--       when the design matrix has positive rank.
--
--   This generalizes `linear_empiricalSphere_nonempty` by using `0 < designMatrixRank x`
--   instead of `hinj : Function.Injective (designMatrixMul x)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L526-L568
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L526-L568

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalSphere_nonempty_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    (hr : 0 < designMatrixRank x)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    (empiricalSphere n (shiftedClass (linearPredictorClass d) f_star) u x).Nonempty := by sorry
