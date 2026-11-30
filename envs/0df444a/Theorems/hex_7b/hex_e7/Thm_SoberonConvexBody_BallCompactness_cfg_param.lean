-- Prove2me | Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
-- name    : SoberonConvexBody.BallCompactness.cfg_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:14.999578+00:00
-- url     : https://prove2.me/theorems/7be7646f-1954-59fa-b2a2-9f4f81885ce1
-- title:
--   Ball Compactness: cfg param
-- statement:
--   The Ball Compactness construction uses the cfg param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L18-L18
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L18-L18

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.cfg_param (c : HyperplaneCfg) : cfg (param c)=c := by sorry
