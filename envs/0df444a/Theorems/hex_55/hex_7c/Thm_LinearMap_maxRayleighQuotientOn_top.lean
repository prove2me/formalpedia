-- Prove2me | Theorems.hex_55.hex_7c.Thm_LinearMap_maxRayleighQuotientOn_top
-- name    : LinearMap.maxRayleighQuotientOn_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:38.560152+00:00
-- url     : https://prove2.me/theorems/557c6d4c-6090-59c4-bf17-ae4cc4e2d969
-- title:
--   Linear Map: max Rayleigh Quotient On top
-- statement:
--   On the full subspace, the subspace supremum is the global Rayleigh supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L230-L246
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L230-L246

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.maxRayleighQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    maxRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
