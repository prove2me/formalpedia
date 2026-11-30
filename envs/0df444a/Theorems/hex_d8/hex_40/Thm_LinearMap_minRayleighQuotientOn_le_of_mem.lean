-- Prove2me | Theorems.hex_d8.hex_40.Thm_LinearMap_minRayleighQuotientOn_le_of_mem
-- name    : LinearMap.minRayleighQuotientOn_le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:30.330382+00:00
-- url     : https://prove2.me/theorems/d840fc6c-4c23-59b3-a63a-f05fae896c89
-- title:
--   Linear Map: min Rayleigh Quotient On le of mem
-- statement:
--   The restricted Rayleigh infimum is bounded above by every nonzero vector in the subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L163-L166
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L163-L166

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minRayleighQuotientOn_le_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minRayleighQuotientOn T U ≤ rayleighQuotient T x := by sorry
