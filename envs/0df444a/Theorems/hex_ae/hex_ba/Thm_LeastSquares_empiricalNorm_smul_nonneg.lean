-- Prove2me | Theorems.hex_ae.hex_ba.Thm_LeastSquares_empiricalNorm_smul_nonneg
-- name    : LeastSquares.empiricalNorm_smul_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:28.737354+00:00
-- url     : https://prove2.me/theorems/aeba61d2-4e7c-5165-808a-bcde2914a565
-- title:
--   Least Squares: empirical Norm smul nonneg
-- statement:
--   For non-negative scalar, norm scales directly
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L309-L311
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L309-L311

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalNorm_smul_nonneg (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (f : Fin n → ℝ) :
    empiricalNorm n (α • f) = α * empiricalNorm n f := by sorry
