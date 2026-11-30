-- Prove2me | Theorems.hex_67.hex_27.Thm_Submodule_orthogonalProjectionOnto_apply_eq_sum
-- name    : Submodule.orthogonalProjectionOnto_apply_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:06:00.638818+00:00
-- url     : https://prove2.me/theorems/67279cfe-790e-5794-8bd9-5087980e8e57
-- title:
--   Submodule: orthogonal Projection Onto apply eq sum
-- statement:
--   Orthogonal projection onto `U`, valued in `U`, expanded in an orthonormal basis of `U`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L707-L711
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L707-L711

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.orthogonalProjectionOnto_apply_eq_sum
    (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.orthogonalProjectionOnto x =
      ∑ i : ι, inner 𝕜 (b i : E) x • b i := by sorry
