-- Prove2me | Theorems.hex_cf.hex_33.Thm_LinearMap_courantFischerMinMax_finrank
-- name    : LinearMap.courantFischerMinMax_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:45.98415+00:00
-- url     : https://prove2.me/theorems/cf336885-87a6-55b6-a1c8-d42f8fbb3964
-- title:
--   Linear Map: courant Fischer Min Max finrank
-- statement:
--   Full-dimensional endpoint of the `min_dim max` Courant-Fischer quantity: minimizing the maximum
--   over all full-dimensional subspaces is the global Rayleigh supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L298-L323
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L298-L323

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.courantFischerMinMax_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMinMax T (finrank 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
