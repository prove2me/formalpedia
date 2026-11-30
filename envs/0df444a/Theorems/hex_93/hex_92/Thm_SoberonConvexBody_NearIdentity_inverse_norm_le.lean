-- Prove2me | Theorems.hex_93.hex_92.Thm_SoberonConvexBody_NearIdentity_inverse_norm_le
-- name    : SoberonConvexBody.NearIdentity.inverse_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:58.725903+00:00
-- url     : https://prove2.me/theorems/9392d81f-9822-5b91-a8c4-2dc672ceface
-- title:
--   Near Identity: inverse norm le
-- statement:
--   The Near Identity construction uses the inverse norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L90-L99
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L90-L99

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.inverse_norm_le (e : E4 ≃ₗ[Real] E4) (k : Real) (hk : k ≤ 1/2)
    (he : forall x, norm (e x-x) ≤ k*norm x) (x : E4) :
    norm (e.symm x) ≤ 2*norm x := by sorry
