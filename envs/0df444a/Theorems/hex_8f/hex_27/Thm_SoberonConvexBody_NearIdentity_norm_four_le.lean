-- Prove2me | Theorems.hex_8f.hex_27.Thm_SoberonConvexBody_NearIdentity_norm_four_le
-- name    : SoberonConvexBody.NearIdentity.norm_four_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:48.918628+00:00
-- url     : https://prove2.me/theorems/8f27daf6-9c9a-5325-b846-9b8f76bc33bf
-- title:
--   Near Identity: norm four le
-- statement:
--   The Near Identity construction uses the norm four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L16-L30
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L16-L30

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.norm_four_le (x : E4) (a : Real) (ha : 0 ≤ a)
    (h : forall i : Fin 4, |x i| ≤ a) : norm x ≤ 4*a := by sorry
