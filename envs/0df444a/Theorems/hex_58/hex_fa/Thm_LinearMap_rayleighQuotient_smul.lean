-- Prove2me | Theorems.hex_58.hex_fa.Thm_LinearMap_rayleighQuotient_smul
-- name    : LinearMap.rayleighQuotient_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:27.602492+00:00
-- url     : https://prove2.me/theorems/58fa5fdb-347b-5f39-ab46-e4a43942314e
-- title:
--   Linear Map: rayleigh Quotient smul
-- statement:
--   The Rayleigh quotient is unchanged under nonzero scalar multiplication.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L107-L112
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L107-L112

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.rayleighQuotient_smul [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    rayleighQuotient T (c • x) = rayleighQuotient T x := by sorry
