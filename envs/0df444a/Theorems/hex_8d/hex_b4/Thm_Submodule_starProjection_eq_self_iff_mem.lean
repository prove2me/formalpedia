-- Prove2me | Theorems.hex_8d.hex_b4.Thm_Submodule_starProjection_eq_self_iff_mem
-- name    : Submodule.starProjection_eq_self_iff_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:36.051445+00:00
-- url     : https://prove2.me/theorems/8db44da8-719c-5e27-8771-b1fb50dc4704
-- title:
--   Submodule: star Projection eq self iff mem
-- statement:
--   The fixed points of the orthogonal projection onto `U` are exactly the vectors in `U`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L703-L704
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L703-L704

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.starProjection_eq_self_iff_mem {x : E} : U.starProjection x = x ↔ x ∈ U := by sorry
