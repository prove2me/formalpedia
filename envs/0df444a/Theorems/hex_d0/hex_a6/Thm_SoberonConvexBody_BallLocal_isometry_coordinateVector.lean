-- Prove2me | Theorems.hex_d0.hex_a6.Thm_SoberonConvexBody_BallLocal_isometry_coordinateVector
-- name    : SoberonConvexBody.BallLocal.isometry_coordinateVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:20.310234+00:00
-- url     : https://prove2.me/theorems/d0a6c41e-580a-58e1-9731-111af77a3657
-- title:
--   Ball Local: isometry coordinate Vector
-- statement:
--   The Ball Local construction uses the isometry coordinate Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L27-L30
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L27-L30

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.isometry_coordinateVector (q : Fin 4 -> E4) (hq : IsONFrame q) (j : Fin 4) :
    hq.toIsometry (coordinateVector j) = q j := by sorry
