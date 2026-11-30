-- Prove2me | Theorems.hex_95.hex_2e.Thm_SoberonConvexBody_BallReflection_single_integral_centered
-- name    : SoberonConvexBody.BallReflection.single_integral_centered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:22.615328+00:00
-- url     : https://prove2.me/theorems/952e2781-40d2-5646-abdd-8971374ff860
-- title:
--   Ball Reflection: single integral centered
-- statement:
--   The Ball Reflection construction uses the single integral centered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L177-L186
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L177-L186

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.single_integral_centered (a : E4) (ha : norm a=1) :
    (∫ x, single a 0 x ∂ballMeasure)=0 := by sorry
