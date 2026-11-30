-- Prove2me | Theorems.hex_9f.hex_3d.Thm_LinearMap_rayleighQuotient_eq_of_mem_span_singleton
-- name    : LinearMap.rayleighQuotient_eq_of_mem_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:12.026763+00:00
-- url     : https://prove2.me/theorems/9f3dae0b-32f7-54de-9764-84041fd031f1
-- title:
--   Linear Map: rayleigh Quotient eq of mem span singleton
-- statement:
--   On a nonzero line, every nonzero vector has the same Rayleigh quotient as the generator.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L175-L182
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L175-L182

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.rayleighQuotient_eq_of_mem_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    rayleighQuotient T y = rayleighQuotient T x := by sorry
