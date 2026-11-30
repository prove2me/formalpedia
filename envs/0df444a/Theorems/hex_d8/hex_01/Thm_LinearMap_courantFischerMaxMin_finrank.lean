-- Prove2me | Theorems.hex_d8.hex_01.Thm_LinearMap_courantFischerMaxMin_finrank
-- name    : LinearMap.courantFischerMaxMin_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:41.752755+00:00
-- url     : https://prove2.me/theorems/d80131b4-bba6-593a-b5ab-2f7456a6cdd5
-- title:
--   Linear Map: courant Fischer Max Min finrank
-- statement:
--   Full-dimensional endpoint of the `max_dim min` Courant-Fischer quantity: maximizing the minimum
--   over all full-dimensional subspaces is the global Rayleigh infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L267-L292
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L267-L292

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.courantFischerMaxMin_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
