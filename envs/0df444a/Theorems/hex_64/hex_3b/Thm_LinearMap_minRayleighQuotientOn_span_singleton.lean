-- Prove2me | Theorems.hex_64.hex_3b.Thm_LinearMap_minRayleighQuotientOn_span_singleton
-- name    : LinearMap.minRayleighQuotientOn_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:32.290593+00:00
-- url     : https://prove2.me/theorems/643b28bd-dab0-5df1-8295-5064bb1c7fc1
-- title:
--   Linear Map: min Rayleigh Quotient On span singleton
-- statement:
--   The minimum Rayleigh quotient over a nonzero line is the generator's Rayleigh quotient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L185-L195
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L185-L195

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minRayleighQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x : E} (hx : x ≠ 0) :
    minRayleighQuotientOn T (𝕜 ∙ x) = rayleighQuotient T x := by sorry
