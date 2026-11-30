-- Prove2me | Theorems.hex_5c.hex_cc.Thm_LinearMap_minSingularQuotientOn_le_of_mem
-- name    : LinearMap.minSingularQuotientOn_le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:54.196154+00:00
-- url     : https://prove2.me/theorems/5ccc416c-13c4-58a1-a814-a71d724ec84e
-- title:
--   Linear Map: min Singular Quotient On le of mem
-- statement:
--   The restricted singular-quotient infimum is bounded above by every nonzero vector in the subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L476-L479
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L476-L479

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minSingularQuotientOn_le_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minSingularQuotientOn T U ≤ singularQuotient T x := by sorry
