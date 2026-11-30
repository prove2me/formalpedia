-- Prove2me | Theorems.hex_d9.hex_13.Thm_LinearMap_IsSymmetric_norm_sq_eq_sum_norm_sq_repr
-- name    : LinearMap.IsSymmetric.norm_sq_eq_sum_norm_sq_repr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:10.459598+00:00
-- url     : https://prove2.me/theorems/d9138a10-b5f0-5042-8214-28a16e54de30
-- title:
--   Is Symmetric: norm sq eq sum norm sq repr
-- statement:
--   Parseval identity in the self-adjoint eigenbasis, stated with the same coordinates used in the
--   Rayleigh-numerator expansion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L857-L865
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L857-L865

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem LinearMap.IsSymmetric.norm_sq_eq_sum_norm_sq_repr {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by sorry
