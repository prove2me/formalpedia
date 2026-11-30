-- Prove2me | Theorems.hex_89.hex_f9.Thm_LinearMap_maxSingularQuotientOn_top
-- name    : LinearMap.maxSingularQuotientOn_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:03.70353+00:00
-- url     : https://prove2.me/theorems/89f94573-ec28-50ae-967c-007ce15e0808
-- title:
--   Linear Map: max Singular Quotient On top
-- statement:
--   On the full subspace, the subspace supremum is the global singular-quotient supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L543-L559
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L543-L559

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.maxSingularQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    maxSingularQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
