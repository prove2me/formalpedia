-- Prove2me | Theorems.hex_a7.hex_9e.Thm_LinearMap_singularQuotient_smul
-- name    : LinearMap.singularQuotient_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:52.478011+00:00
-- url     : https://prove2.me/theorems/a79eb9b3-c96d-5d58-8c3b-64346de3b4d6
-- title:
--   Linear Map: singular Quotient smul
-- statement:
--   The singular quotient is unchanged under nonzero scalar multiplication.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L424-L428
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L424-L428

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularQuotient_smul [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    singularQuotient T (c • x) = singularQuotient T x := by sorry
