-- Prove2me | Theorems.hex_99.hex_18.Thm_LinearMap_IsSymmetric_spectralProjection_eq_self_iff
-- name    : LinearMap.IsSymmetric.spectralProjection_eq_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:21.261156+00:00
-- url     : https://prove2.me/theorems/9918f903-a5d3-5e05-8ea8-a9386c3f4380
-- title:
--   Is Symmetric: spectral Projection eq self iff
-- statement:
--   A spectral projection fixes exactly the vectors in its spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L511-L515
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L511-L515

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

theorem LinearMap.IsSymmetric.spectralProjection_eq_self_iff {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E} :
    hA.spectralProjection hn I x = x ↔ x ∈ hA.spectralSubspace hn I := by sorry
