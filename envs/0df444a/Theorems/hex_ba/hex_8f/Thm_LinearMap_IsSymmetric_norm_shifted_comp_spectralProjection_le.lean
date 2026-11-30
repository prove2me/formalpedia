-- Prove2me | Theorems.hex_ba.hex_8f.Thm_LinearMap_IsSymmetric_norm_shifted_comp_spectralProjection_le
-- name    : LinearMap.IsSymmetric.norm_shifted_comp_spectralProjection_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:02.48019+00:00
-- url     : https://prove2.me/theorems/ba8fff31-fdff-594f-b626-b6641be73667
-- title:
--   Is Symmetric: norm shifted comp spectral Projection le
-- statement:
--   Operator-norm form of `norm_shifted_apply_le_of_mem_spectralSubspace`: if the selected
--   eigenvalues lie in `[c - r, c + r]`, then `‖(A - cI)P‖ ≤ r`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L472-L491
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L472-L491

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

theorem LinearMap.IsSymmetric.norm_shifted_comp_spectralProjection_le {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r) :
    ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ r := by sorry
