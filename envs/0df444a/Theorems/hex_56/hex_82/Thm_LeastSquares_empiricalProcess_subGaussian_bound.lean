-- Prove2me | Theorems.hex_56.hex_82.Thm_LeastSquares_empiricalProcess_subGaussian_bound
-- name    : LeastSquares.empiricalProcess_subGaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:51.643757+00:00
-- url     : https://prove2.me/theorems/56825b6f-6a53-5169-b8f5-16ce06a438be
-- title:
--   Least Squares: empirical Process sub Gaussian bound
-- statement:
--   Corollary: The empirical process increment satisfies the IsSubGaussianProcess definition
--   when we embed functions into a metric space with the empirical norm.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L203-L212
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L203-L212

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_subGaussian_bound (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) ≤
    Real.exp (t^2 * (1 / n) * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by sorry
