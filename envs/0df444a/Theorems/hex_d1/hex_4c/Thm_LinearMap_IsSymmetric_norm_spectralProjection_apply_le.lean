-- Prove2me | Theorems.hex_d1.hex_4c.Thm_LinearMap_IsSymmetric_norm_spectralProjection_apply_le
-- name    : LinearMap.IsSymmetric.norm_spectralProjection_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:30.524224+00:00
-- url     : https://prove2.me/theorems/d14c04ba-dfc9-55da-a64b-4aa87cd81ee5
-- title:
--   Is Symmetric: norm spectral Projection apply le
-- statement:
--   Pointwise contractivity of a spectral projection.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L526-L530
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L526-L530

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

theorem LinearMap.IsSymmetric.norm_spectralProjection_apply_le {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (x : E) :
    ‖hA.spectralProjection hn I x‖ ≤ ‖x‖ := by sorry
