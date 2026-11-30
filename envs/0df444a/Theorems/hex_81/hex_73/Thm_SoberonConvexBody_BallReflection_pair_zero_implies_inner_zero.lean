-- Prove2me | Theorems.hex_81.hex_73.Thm_SoberonConvexBody_BallReflection_pair_zero_implies_inner_zero
-- name    : SoberonConvexBody.BallReflection.pair_zero_implies_inner_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:53.007362+00:00
-- url     : https://prove2.me/theorems/8173a1c5-01ad-4bfc-a50a-e00c29eed6b7
-- title:
--   Ball Reflection: pair zero implies inner zero
-- statement:
--   The Ball Reflection construction uses the pair zero implies inner zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L358-L368
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L358-L368

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.pair_zero_implies_inner_zero (a b : E4) (ha : norm a=1) (hb : norm b=1)
    (hz : (∫ x, pair a b x ∂ballMeasure)=0) : inner Real a b=0 := by sorry
