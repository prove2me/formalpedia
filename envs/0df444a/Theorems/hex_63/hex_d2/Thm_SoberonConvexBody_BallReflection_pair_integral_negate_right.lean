-- Prove2me | Theorems.hex_63.hex_d2.Thm_SoberonConvexBody_BallReflection_pair_integral_negate_right
-- name    : SoberonConvexBody.BallReflection.pair_integral_negate_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:52.636609+00:00
-- url     : https://prove2.me/theorems/63d2023b-4089-5392-a749-c85c5d0ed850
-- title:
--   Ball Reflection: pair integral negate right
-- statement:
--   The Ball Reflection construction uses the pair integral negate right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L350-L356
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L350-L356

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.pair_integral_negate_right (a b : E4) (hb : b ≠ 0) :
    (∫ x, pair a (-b) x ∂ballMeasure) = -(∫ x, pair a b x ∂ballMeasure) := by sorry
