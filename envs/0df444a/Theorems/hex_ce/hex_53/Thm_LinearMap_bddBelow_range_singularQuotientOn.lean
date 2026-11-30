-- Prove2me | Theorems.hex_ce.hex_53.Thm_LinearMap_bddBelow_range_singularQuotientOn
-- name    : LinearMap.bddBelow_range_singularQuotientOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:58.014728+00:00
-- url     : https://prove2.me/theorems/ce531074-04ea-54d5-9d10-e457a589f750
-- title:
--   Linear Map: bdd Below range singular Quotient On
-- statement:
--   Singular quotients restricted to a subspace are bounded below.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L467-L473
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L467-L473

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddBelow_range_singularQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    BddBelow (Set.range fun x : { x : U // (x : E) ≠ 0 } => singularQuotient T x) := by sorry
