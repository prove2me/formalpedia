-- Prove2me | Theorems.hex_67.hex_bb.Thm_SoberonConvexBody_BallCompactness_continuousAt_closedSign
-- name    : SoberonConvexBody.BallCompactness.continuousAt_closedSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:01.900065+00:00
-- url     : https://prove2.me/theorems/67bb2a85-46c7-5f86-b59f-e73bb712b601
-- title:
--   Ball Compactness: continuous At closed Sign
-- statement:
--   The Ball Compactness construction uses the continuous At closed Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L44-L59
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L44-L59

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.continuousAt_closedSign {r : Real} (hr : r ≠ 0) : ContinuousAt closedSign r := by sorry
