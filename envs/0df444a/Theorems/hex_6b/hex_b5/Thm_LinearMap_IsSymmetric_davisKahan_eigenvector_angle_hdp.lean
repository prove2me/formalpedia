-- Prove2me | Theorems.hex_6b.hex_b5.Thm_LinearMap_IsSymmetric_davisKahan_eigenvector_angle_hdp
-- name    : LinearMap.IsSymmetric.davisKahan_eigenvector_angle_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:07.835156+00:00
-- url     : https://prove2.me/theorems/6bb59035-2826-576a-baf5-659ac00f1704
-- title:
--   Is Symmetric: davis Kahan eigenvector angle hdp
-- statement:
--   HDP Theorem 4.1.15, Davis-Kahan eigenvector angle inequality.  The gap hypothesis is stated as
--   `δ = min_{i : i ≠ k} |λ_k - λ_i|`, encoded by `IsLeast` for the finite set of non-`k` gaps.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1020-L1030
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1020-L1030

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

theorem LinearMap.IsSymmetric.davisKahan_eigenvector_angle_hdp {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : IsLeast
      ((fun i : { i : Fin n // i ≠ k } =>
        |hA.eigenvalues hn k - hA.eigenvalues hn i.1|) '' Set.univ) δ) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by sorry
