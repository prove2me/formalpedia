-- Prove2me | Theorems.hex_a6.hex_ef.Thm_LeastSquares_empiricalNorm_add_le
-- name    : LeastSquares.empiricalNorm_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:07.507465+00:00
-- url     : https://prove2.me/theorems/a6efc503-3a96-57e7-abd3-c3e2897cf623
-- title:
--   Least Squares: empirical Norm add le
-- statement:
--   Helper: Minkowski inequality for empirical norm (addition form)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L101-L119
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L101-L119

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

theorem LeastSquares.empiricalNorm_add_le (n : ℕ) (a b : Fin n → ℝ) :
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (a i + b i)^2) ≤
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (a i)^2) + Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (b i)^2) := by sorry
