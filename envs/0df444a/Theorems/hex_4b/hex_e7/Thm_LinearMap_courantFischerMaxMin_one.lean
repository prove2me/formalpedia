-- Prove2me | Theorems.hex_4b.hex_e7.Thm_LinearMap_courantFischerMaxMin_one
-- name    : LinearMap.courantFischerMaxMin_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:46.726801+00:00
-- url     : https://prove2.me/theorems/4be7cfc8-b675-5a5c-a66d-b25f1d6eac31
-- title:
--   Linear Map: courant Fischer Max Min one
-- statement:
--   One-dimensional endpoint of the `max_dim min` Courant-Fischer quantity: maximizing over lines is
--   the global Rayleigh supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L329-L364
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L329-L364

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.courantFischerMaxMin_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMaxMin T 1 =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
