-- Prove2me | Theorems.hex_c4.hex_a9.Thm_SoberonConvexBody_BallReflection_pair_integral_pos
-- name    : SoberonConvexBody.BallReflection.pair_integral_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:38.606934+00:00
-- url     : https://prove2.me/theorems/c4a9c751-1993-5880-b509-182386535c83
-- title:
--   Ball Reflection: pair integral pos
-- statement:
--   Strict positive correlation needs no evaluation of an arcsine integral.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L263-L348
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L263-L348

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.pair_integral_pos (a b : E4) (ha : norm a=1)
    (halpha : 0 < inner Real a b) : 0 < ∫ x, pair a b x ∂ballMeasure := by sorry
