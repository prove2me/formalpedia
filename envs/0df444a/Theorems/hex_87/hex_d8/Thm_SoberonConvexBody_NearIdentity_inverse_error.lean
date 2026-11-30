-- Prove2me | Theorems.hex_87.hex_d8.Thm_SoberonConvexBody_NearIdentity_inverse_error
-- name    : SoberonConvexBody.NearIdentity.inverse_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:38.591778+00:00
-- url     : https://prove2.me/theorems/87d875a0-ed93-4133-98cd-7a10c5d10d33
-- title:
--   Near Identity: inverse error
-- statement:
--   The Near Identity construction uses the inverse error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L101-L108
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L101-L108

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.inverse_error (e : E4 ≃ₗ[Real] E4) (k : Real) (hk0 : 0 ≤ k)
    (hk : k ≤ 1/2) (he : forall x, norm (e x-x) ≤ k*norm x) (x : E4) :
    norm (e.symm x-x) ≤ 2*k*norm x := by sorry
