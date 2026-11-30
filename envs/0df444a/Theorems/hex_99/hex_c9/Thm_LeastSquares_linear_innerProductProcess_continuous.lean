-- Prove2me | Theorems.hex_99.hex_c9.Thm_LeastSquares_linear_innerProductProcess_continuous
-- name    : LeastSquares.linear_innerProductProcess_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:32.972555+00:00
-- url     : https://prove2.me/theorems/99c91a7c-bd12-51c1-b6b9-514d7edb5610
-- title:
--   Least Squares: linear inner Product Process continuous
-- statement:
--   Inner product process is continuous when restricted to the linear localized ball image.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L31-L37
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L31-L37

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_innerProductProcess_continuous
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (w : Fin n → ℝ) :
    Continuous (fun (v : ↥(linearLocalizedBallImage n d δ x)) => innerProductProcess n v.1 w) := by sorry
