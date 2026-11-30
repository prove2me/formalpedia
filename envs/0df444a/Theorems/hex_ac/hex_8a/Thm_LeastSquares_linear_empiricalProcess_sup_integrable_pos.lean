-- Prove2me | Theorems.hex_ac.hex_8a.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_pos
-- name    : LeastSquares.linear_empiricalProcess_sup_integrable_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:34.347486+00:00
-- url     : https://prove2.me/theorems/ac8ab039-7dd4-5c2f-83e2-1afffd75e18a
-- title:
--   Least Squares: linear empirical Process sup integrable pos
-- statement:
--   The supremum of empirical process (positive direction) is integrable for linear predictors.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L133-L137
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L133-L137

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalProcess_sup_integrable_pos (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      empiricalProcess n x g w) (stdGaussianPi n) := by sorry
