-- Prove2me | Theorems.hex_ab.hex_1d.Thm_SoberonConvexBody_BallCompactness_continuous_deviation
-- name    : SoberonConvexBody.BallCompactness.continuous_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:09.311306+00:00
-- url     : https://prove2.me/theorems/ab1d1fde-cb91-5a88-8fb8-9f21e62cb3a0
-- title:
--   Ball Compactness: continuous deviation
-- statement:
--   The Ball Compactness construction uses the continuous deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L97-L106
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L97-L106

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.continuous_deviation : Continuous deviation := by sorry
