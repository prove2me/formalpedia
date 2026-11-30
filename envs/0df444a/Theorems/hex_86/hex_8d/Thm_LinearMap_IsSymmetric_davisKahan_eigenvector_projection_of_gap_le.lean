-- Prove2me | Theorems.hex_86.hex_8d.Thm_LinearMap_IsSymmetric_davisKahan_eigenvector_projection_of_gap_le
-- name    : LinearMap.IsSymmetric.davisKahan_eigenvector_projection_of_gap_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:46.135602+00:00
-- url     : https://prove2.me/theorems/868d339a-4c0b-59a5-ab0e-8a93abaadd09
-- title:
--   Is Symmetric: davis Kahan eigenvector projection of gap le
-- statement:
--   Davis-Kahan eigenvector perturbation in projection form.  If the `k`th eigenvalue of `A` is
--   separated from all other eigenvalues by at least `δ`, then the component of `u_k(A)` orthogonal
--   to `v_k(B)` is bounded by `2 ‖A - B‖ / δ`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L889-L1000
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L889-L1000

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A0 B0 : V →ₗ[ℝ] V}

theorem LinearMap.IsSymmetric.davisKahan_eigenvector_projection_of_gap_le {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    ‖(((ℝ ∙ hB.eigenvectorBasis hn k)ᗮ).starProjection
        (hA.eigenvectorBasis hn k) : V)‖ ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by sorry
