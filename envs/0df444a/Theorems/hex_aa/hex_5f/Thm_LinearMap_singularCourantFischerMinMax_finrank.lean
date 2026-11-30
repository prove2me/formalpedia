-- Prove2me | Theorems.hex_aa.hex_5f.Thm_LinearMap_singularCourantFischerMinMax_finrank
-- name    : LinearMap.singularCourantFischerMinMax_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:14.594641+00:00
-- url     : https://prove2.me/theorems/aa5f5851-8c71-5fac-a488-2cfa9c7d160d
-- title:
--   Linear Map: singular Courant Fischer Min Max finrank
-- statement:
--   Full-dimensional endpoint of the singular `min_dim max` quantity: minimizing the maximum over
--   all full-dimensional subspaces is the global singular-quotient supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L610-L635
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L610-L635

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularCourantFischerMinMax_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMinMax T (finrank 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
