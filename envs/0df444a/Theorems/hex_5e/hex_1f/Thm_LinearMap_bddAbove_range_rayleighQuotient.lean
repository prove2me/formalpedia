-- Prove2me | Theorems.hex_5e.hex_1f.Thm_LinearMap_bddAbove_range_rayleighQuotient
-- name    : LinearMap.bddAbove_range_rayleighQuotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:26.502554+00:00
-- url     : https://prove2.me/theorems/5e1f29a9-2b5d-5e8d-8d41-ef8eb51b361e
-- title:
--   Linear Map: bdd Above range rayleigh Quotient
-- statement:
--   The Rayleigh quotients of a finite-dimensional linear endomorphism are bounded above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L115-L123
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L115-L123

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddAbove_range_rayleighQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by sorry
