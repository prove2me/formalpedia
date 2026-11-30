-- Prove2me | Theorems.hex_96.hex_b7.Thm_LinearMap_courantFischerMinMax_one
-- name    : LinearMap.courantFischerMinMax_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:47.309726+00:00
-- url     : https://prove2.me/theorems/96b753e0-b49b-5bae-be07-df64fe16c2a0
-- title:
--   Linear Map: courant Fischer Min Max one
-- statement:
--   One-dimensional endpoint of the `min_dim max` Courant-Fischer quantity: minimizing over lines is
--   the global Rayleigh infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L370-L405
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L370-L405

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.courantFischerMinMax_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMinMax T 1 =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
