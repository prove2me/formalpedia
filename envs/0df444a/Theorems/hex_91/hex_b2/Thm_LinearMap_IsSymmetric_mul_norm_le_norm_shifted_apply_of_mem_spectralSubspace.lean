-- Prove2me | Theorems.hex_91.hex_b2.Thm_LinearMap_IsSymmetric_mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:57.427877+00:00
-- url     : https://prove2.me/theorems/91b2acc1-ef2f-52bc-b72f-c9412eb4b286
-- title:
--   Is Symmetric: mul norm le norm shifted apply of mem spectral Subspace
-- statement:
--   If all selected eigenvalues are at distance at least `r` from `c`, then the centered operator
--   `A - cI` expands the corresponding spectral subspace by at least `r`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L385-L427
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L385-L427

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

theorem LinearMap.IsSymmetric.mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|) {x : E}
    (hx : x ∈ hA.spectralSubspace hn J) :
    r * ‖x‖ ≤ ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x‖ := by sorry
