-- Prove2me | Theorems.hex_7c.hex_37.Thm_LinearMap_bddBelow_range_singularQuotient
-- name    : LinearMap.bddBelow_range_singularQuotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:54.797314+00:00
-- url     : https://prove2.me/theorems/7c370056-459f-5ed8-a3c0-85794e4c0ed0
-- title:
--   Linear Map: bdd Below range singular Quotient
-- statement:
--   Singular quotients of a finite-dimensional linear map are bounded below.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L449-L455
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L449-L455

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddBelow_range_singularQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) :
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by sorry
