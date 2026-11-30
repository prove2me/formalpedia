-- Prove2me | Theorems.hex_8c.hex_8a.Thm_LinearMap_singularCourantFischerMaxMin_one
-- name    : LinearMap.singularCourantFischerMaxMin_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:15.489667+00:00
-- url     : https://prove2.me/theorems/8c8a74b7-e41a-5819-96a2-6666b4b60c07
-- title:
--   Linear Map: singular Courant Fischer Max Min one
-- statement:
--   One-dimensional endpoint of the singular `max_dim min` quantity: maximizing over lines is the
--   global singular-quotient supremum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L641-L676
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L641-L676

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularCourantFischerMaxMin_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMaxMin T 1 =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
