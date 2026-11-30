-- Prove2me | Theorems.hex_92.hex_0a.Thm_SoberonConvexBody_BallReflection_reflection_sign_difference_nonneg
-- name    : SoberonConvexBody.BallReflection.reflection_sign_difference_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:52.485688+00:00
-- url     : https://prove2.me/theorems/920a601e-7723-5cb5-9fe5-c35821017632
-- title:
--   Ball Reflection: reflection sign difference nonneg
-- statement:
--   The Ball Reflection construction uses the reflection sign difference nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L248-L260
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L248-L260

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.reflection_sign_difference_nonneg (p q alpha : Real) (ha : 0 ≤ alpha) :
    0 ≤ closedSign p*(closedSign q-closedSign (q-2*alpha*p)) := by sorry
