-- Prove2me | Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
-- name    : SoberonConvexBody.BallReflection.reflection_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:59.199563+00:00
-- url     : https://prove2.me/theorems/7e19d418-48f7-5b18-8c08-74541886c406
-- title:
--   Ball Reflection: reflection apply
-- statement:
--   The Ball Reflection construction uses the reflection apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L108-L109
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L108-L109

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.reflection_apply (a : E4) (ha : norm a=1) (x : E4) :
    reflection a ha x=reflectFun a x := by sorry

attribute [defeq] SoberonConvexBody.BallReflection.reflection_apply
