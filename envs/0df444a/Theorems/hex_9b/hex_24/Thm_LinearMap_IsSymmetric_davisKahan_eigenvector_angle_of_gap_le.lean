-- Prove2me | Theorems.hex_9b.hex_24.Thm_LinearMap_IsSymmetric_davisKahan_eigenvector_angle_of_gap_le
-- name    : LinearMap.IsSymmetric.davisKahan_eigenvector_angle_of_gap_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:47.182148+00:00
-- url     : https://prove2.me/theorems/9b24ec9a-f47b-5ea9-9147-86f3da179b58
-- title:
--   Is Symmetric: davis Kahan eigenvector angle of gap le
-- statement:
--   Davis-Kahan eigenvector angle inequality under a lower-bound gap hypothesis.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1003-L1014
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1003-L1014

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

theorem LinearMap.IsSymmetric.davisKahan_eigenvector_angle_of_gap_le {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by sorry
