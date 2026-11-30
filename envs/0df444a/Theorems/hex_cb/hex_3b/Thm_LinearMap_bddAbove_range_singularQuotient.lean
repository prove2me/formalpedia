-- Prove2me | Theorems.hex_cb.hex_3b.Thm_LinearMap_bddAbove_range_singularQuotient
-- name    : LinearMap.bddAbove_range_singularQuotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:51.406188+00:00
-- url     : https://prove2.me/theorems/cb3b44a7-3075-5e12-859e-913aa4403647
-- title:
--   Linear Map: bdd Above range singular Quotient
-- statement:
--   Singular quotients of a finite-dimensional linear map are bounded above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L439-L446
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L439-L446

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.bddAbove_range_singularQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by sorry
