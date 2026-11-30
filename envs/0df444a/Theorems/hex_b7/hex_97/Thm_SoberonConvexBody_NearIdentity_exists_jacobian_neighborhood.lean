-- Prove2me | Theorems.hex_b7.hex_97.Thm_SoberonConvexBody_NearIdentity_exists_jacobian_neighborhood
-- name    : SoberonConvexBody.NearIdentity.exists_jacobian_neighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:06.612957+00:00
-- url     : https://prove2.me/theorems/b7975d63-2abb-5ca6-a6f0-bd21d5c057af
-- title:
--   Near Identity: exists jacobian neighborhood
-- statement:
--   One neighborhood of the identity controls the determinant uniformly.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L129-L157
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L129-L157

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.exists_jacobian_neighborhood :
    ∃ eta : Real, 0 < eta ∧
      forall e : E4 ≃ₗ[Real] E4,
        norm (e.toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id Real E4) < eta ->
        1/2 ≤ jacobian e ∧ jacobian e ≤ 2 := by sorry
