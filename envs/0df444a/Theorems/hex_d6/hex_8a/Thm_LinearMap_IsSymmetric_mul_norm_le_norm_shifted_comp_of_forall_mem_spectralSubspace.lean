-- Prove2me | Theorems.hex_d6.hex_8a.Thm_LinearMap_IsSymmetric_mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:59.718212+00:00
-- url     : https://prove2.me/theorems/d68ae6bd-99e2-5b30-bee2-a42909d0fe65
-- title:
--   Is Symmetric: mul norm le norm shifted comp of forall mem spectral Subspace
-- statement:
--   Operator-norm form of `mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace`: if the range of
--   `S` lies in a spectral subspace on which `A - cI` expands by at least `r`, then
--   `r * ‖S‖ ≤ ‖(A - cI)S‖`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L434-L466
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L434-L466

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

theorem LinearMap.IsSymmetric.mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|)
    (S : E →L[𝕜] E) (hS : ∀ x : E, S x ∈ hA.spectralSubspace hn J) :
    r * ‖S‖ ≤
      ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp S‖ := by sorry
