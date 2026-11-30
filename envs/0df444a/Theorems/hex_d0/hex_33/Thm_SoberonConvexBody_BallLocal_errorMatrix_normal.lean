-- Prove2me | Theorems.hex_d0.hex_33.Thm_SoberonConvexBody_BallLocal_errorMatrix_normal
-- name    : SoberonConvexBody.BallLocal.errorMatrix_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:23.081808+00:00
-- url     : https://prove2.me/theorems/d033ebc9-6e5f-5c0d-b2c3-309943c7485a
-- title:
--   Ball Local: error Matrix normal
-- statement:
--   The Ball Local construction uses the error Matrix normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L32-L36
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L32-L36

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.errorMatrix_normal (c : HyperplaneCfg) (q : Fin 4 -> E4) (hq : IsONFrame q)
    (e : E4 ≃ₗ[Real] E4) (he : forall x, e x = normalMap hq c.normal x)
    (i j : Fin 4) :
    errorMatrix e i j = inner Real (c.normal i) (q j) - if i=j then 1 else 0 := by sorry
