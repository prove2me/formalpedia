-- Prove2me | Theorems.hex_74.hex_0d.Thm_SoberonConvexBody_BallCompactness_offset_le_deviation
-- name    : SoberonConvexBody.BallCompactness.offset_le_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:15.74413+00:00
-- url     : https://prove2.me/theorems/740d5da5-7139-5543-bc80-0b0c163e81e7
-- title:
--   Ball Compactness: offset le deviation
-- statement:
--   The Ball Compactness construction uses the offset le deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L108-L114
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L108-L114

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.offset_le_deviation (p : Param) (i : Fin 4) : |p.2 i| ≤ deviation p := by sorry
