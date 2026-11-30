-- Prove2me | Theorems.hex_7d.hex_d5.Thm_LinearMap_bddAbove_range_rayleighQuotientOn
-- name    : LinearMap.bddAbove_range_rayleighQuotientOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:40.035894+00:00
-- url     : https://prove2.me/theorems/7dd50021-35dd-5456-bb87-c7da94cf1a32
-- title:
--   Linear Map: bdd Above range rayleigh Quotient On
-- statement:
--   Rayleigh quotients restricted to a subspace are bounded above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L145-L151
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L145-L151

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddAbove_range_rayleighQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => rayleighQuotient T x) := by sorry
