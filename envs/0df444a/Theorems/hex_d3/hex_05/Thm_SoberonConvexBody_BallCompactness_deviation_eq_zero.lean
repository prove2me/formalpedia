-- Prove2me | Theorems.hex_d3.hex_05.Thm_SoberonConvexBody_BallCompactness_deviation_eq_zero
-- name    : SoberonConvexBody.BallCompactness.deviation_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:24.19304+00:00
-- url     : https://prove2.me/theorems/d3056846-2e97-56fd-950f-b192351ccfbf
-- title:
--   Ball Compactness: deviation eq zero
-- statement:
--   The Ball Compactness construction uses the deviation eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L135-L145
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L135-L145

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.deviation_eq_zero (p : Param) (hoff : forall i, p.2 i=0)
    (hn : IsONFrame p.1) : deviation p=0 := by sorry
