-- Prove2me | Theorems.hex_98.hex_3f.Thm_LeastSquares_linear_empiricalSphere_nonempty
-- name    : LeastSquares.linear_empiricalSphere_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:16.425153+00:00
-- url     : https://prove2.me/theorems/983f1872-342f-5928-8751-80c5b8fb8e34
-- title:
--   Least Squares: linear empirical Sphere nonempty
-- statement:
--   The empirical sphere at any positive radius is nonempty for linear predictors
--       when the design matrix is injective.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L164-L220
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L164-L220

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalSphere_nonempty (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    (empiricalSphere n (shiftedClass (linearPredictorClass d) f_star) u x).Nonempty := by sorry
