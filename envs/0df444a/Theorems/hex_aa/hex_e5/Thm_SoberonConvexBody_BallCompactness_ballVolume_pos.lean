-- Prove2me | Theorems.hex_aa.hex_e5.Thm_SoberonConvexBody_BallCompactness_ballVolume_pos
-- name    : SoberonConvexBody.BallCompactness.ballVolume_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:31.975451+00:00
-- url     : https://prove2.me/theorems/aae5b880-224b-485a-a47a-83901970157e
-- title:
--   Ball Compactness: ball Volume pos
-- statement:
--   The Ball Compactness construction uses the ball Volume pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L229-L232
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L229-L232

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.ballVolume_pos : 0 < ballVolume := by sorry
