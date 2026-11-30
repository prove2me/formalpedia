-- Prove2me | Theorems.hex_a6.hex_92.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace_orthogonal
-- name    : LinearMap.IsSymmetric.map_mem_spectralSubspace_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:38.473803+00:00
-- url     : https://prove2.me/theorems/a692d67d-7087-5628-b7fb-c4620ee9d8a1
-- title:
--   Is Symmetric: map mem spectral Subspace orthogonal
-- statement:
--   The orthogonal complement of a spectral subspace is also invariant.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L176-L183
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L176-L183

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

theorem LinearMap.IsSymmetric.map_mem_spectralSubspace_orthogonal {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E}
    (hx : x ∈ (hA.spectralSubspace hn I)ᗮ) :
    A x ∈ (hA.spectralSubspace hn I)ᗮ := by sorry
