-- Prove2me | Theorems.hex_6f.hex_74.Thm_LeastSquares_empiricalProcess_increment_eq_weighted_sum
-- name    : LeastSquares.empiricalProcess_increment_eq_weighted_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:34.25552+00:00
-- url     : https://prove2.me/theorems/6f747b76-0703-5c32-b36a-481374a3db29
-- title:
--   Least Squares: empirical Process increment eq weighted sum
-- statement:
--   The increment Z_{g₁} - Z_{g₂} equals the weighted sum (1/n) Σᵢ wᵢ dᵢ
--   where dᵢ = g₁(xᵢ) - g₂(xᵢ)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L70-L76
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L70-L76

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_increment_eq_weighted_sum (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    ∑ i, (n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i) * w i := by sorry
