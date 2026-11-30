-- Prove2me | Theorems.hex_cf.hex_18.Thm_SoberonConvexBody_NearIdentity_opNorm_error
-- name    : SoberonConvexBody.NearIdentity.opNorm_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:55.042339+00:00
-- url     : https://prove2.me/theorems/cf1816b2-7916-40ff-aa1c-1f49aa729a07
-- title:
--   Near Identity: op Norm error
-- statement:
--   The Near Identity construction uses the op Norm error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L159-L165
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L159-L165

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.opNorm_error (e : E4 ≃ₗ[Real] E4) (k : Real) (hk0 : 0 ≤ k)
    (he : forall x, norm (e x-x) ≤ k*norm x) :
    norm (e.toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id Real E4) ≤ k := by sorry
