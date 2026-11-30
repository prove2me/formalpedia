-- Prove2me | Theorems.hex_71.hex_30.Thm_SoberonConvexBody_BallCompactness_offsets_bounded_of_small_low
-- name    : SoberonConvexBody.BallCompactness.offsets_bounded_of_small_low
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:31.799131+00:00
-- url     : https://prove2.me/theorems/71300f90-6dac-4965-8c9b-0d6dbf0ccb54
-- title:
--   Ball Compactness: offsets bounded of small low
-- statement:
--   The Ball Compactness construction uses the offsets bounded of small low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L258-L268
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L258-L268

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.offsets_bounded_of_small_low (c : HyperplaneCfg) (hc : UnitCfg c) (b : Real)
    (hb : b < ballVolume)
    (hs : forall i, |walsh ballMeasure c {i}| ≤ b) : forall i, |c.offset i| ≤ 2 := by sorry
