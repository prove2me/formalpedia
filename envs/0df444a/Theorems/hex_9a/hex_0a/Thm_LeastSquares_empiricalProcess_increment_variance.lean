-- Prove2me | Theorems.hex_9a.hex_0a.Thm_LeastSquares_empiricalProcess_increment_variance
-- name    : LeastSquares.empiricalProcess_increment_variance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:34.178909+00:00
-- url     : https://prove2.me/theorems/9a0a3e86-ca0a-5837-a608-597b45772eff
-- title:
--   Least Squares: empirical Process increment variance
-- statement:
--   Variance of the increment equals ‖g₁ - g₂‖_n² / n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L79-L90
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L79-L90

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_increment_variance (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) :
    ∑ i, ((n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i))^2 =
    (empiricalNorm n (diffValues n x g₁ g₂))^2 / n := by sorry
