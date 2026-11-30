-- Prove2me | Theorems.hex_4a.hex_ef.Thm_LinearMap_bddBelow_range_rayleighQuotient
-- name    : LinearMap.bddBelow_range_rayleighQuotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:37.502685+00:00
-- url     : https://prove2.me/theorems/4aef825c-b4ff-5bf1-8ca2-66fe7aa4f51b
-- title:
--   Linear Map: bdd Below range rayleigh Quotient
-- statement:
--   The Rayleigh quotients of a finite-dimensional linear endomorphism are bounded below.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L126-L134
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L126-L134

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddBelow_range_rayleighQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) :
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by sorry
