-- Prove2me | Theorems.hex_b1.hex_14.Thm_LeastSquares_linear_empiricalProcess_bddAbove
-- name    : LeastSquares.linear_empiricalProcess_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:21.780158+00:00
-- url     : https://prove2.me/theorems/b114cd75-e00d-501c-8125-8624614b9609
-- title:
--   Least Squares: linear empirical Process bdd Above
-- statement:
--   Helper: BddAbove for conditional iSup of transformed empirical process.
--       Used for both positive and negative cases.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L41-L53
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L41-L53

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalProcess_bddAbove (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|) (w : Fin n → ℝ) :
    BddAbove (Set.range fun g => ⨆ (_ : g ∈ localizedBall (linearPredictorClass d) δ x),
      transform (empiricalProcess n x g w)) := by sorry
