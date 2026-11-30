-- Prove2me | Theorems.hex_d2.hex_58.Thm_LinearMap_IsSymmetric_range_spectralProjection
-- name    : LinearMap.IsSymmetric.range_spectralProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:52:28.57026+00:00
-- url     : https://prove2.me/theorems/d258d478-6b68-5901-8356-a12f642bd500
-- title:
--   Is Symmetric: range spectral Projection
-- statement:
--   The range of a spectral projection is its spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L501-L508
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L501-L508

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

theorem LinearMap.IsSymmetric.range_spectralProjection {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    (hA.spectralProjection hn I).range = hA.spectralSubspace hn I := by sorry
