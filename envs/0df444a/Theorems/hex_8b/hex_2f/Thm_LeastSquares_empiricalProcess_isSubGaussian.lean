-- Prove2me | Theorems.hex_8b.hex_2f.Thm_LeastSquares_empiricalProcess_isSubGaussian
-- name    : LeastSquares.empiricalProcess_isSubGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:51.36941+00:00
-- url     : https://prove2.me/theorems/8b2f6b9f-8494-5a0c-9cc1-2aba3816dfc4
-- title:
--   Least Squares: empirical Process is Sub Gaussian
-- statement:
--   **Main Theorem**: The empirical process is sub-Gaussian with parameter τ = 1/√n.
--
--   This is formulated as: for all g₁, g₂ and all t,
--     E[exp(t (Z_{g₁} - Z_{g₂}))] ≤ exp(t² τ² ‖g₁ - g₂‖_n² / 2)
--   where τ = 1/√n.
--
--   Note: For Gaussian, the bound is actually EQUALITY, making this immediate.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L181-L199
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L181-L199

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_isSubGaussian (n : ℕ) (hn : 0 < n) (x : Fin n → X) :
    let μ := stdGaussianPi n
    let τ := subGaussianParam n
    ∀ g₁ g₂ : X → ℝ, ∀ t : ℝ,
      ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w)) ∂μ ≤
      Real.exp (t^2 * τ^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by sorry
