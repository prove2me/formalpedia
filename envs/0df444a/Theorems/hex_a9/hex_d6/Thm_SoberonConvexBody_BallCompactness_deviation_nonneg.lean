-- Prove2me | Theorems.hex_a9.hex_d6.Thm_SoberonConvexBody_BallCompactness_deviation_nonneg
-- name    : SoberonConvexBody.BallCompactness.deviation_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:08.386135+00:00
-- url     : https://prove2.me/theorems/a9d6bd75-dae4-5ef6-a8fb-b74767cbc12e
-- title:
--   Ball Compactness: deviation nonneg
-- statement:
--   The Ball Compactness construction uses the deviation nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L95-L95
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L95-L95

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.deviation_nonneg (p : Param) : 0 ≤ deviation p := by sorry
