-- Prove2me | Theorems.hex_8a.hex_58.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.map_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:21.552343+00:00
-- url     : https://prove2.me/theorems/8a58468f-395c-4a9e-90b5-608afd57b2bc
-- title:
--   Is Symmetric: map mem spectral Subspace
-- statement:
--   A spectral subspace is invariant under the corresponding self-adjoint operator.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L156-L173
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L156-L173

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

theorem LinearMap.IsSymmetric.map_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    A x ∈ hA.spectralSubspace hn I := by sorry
