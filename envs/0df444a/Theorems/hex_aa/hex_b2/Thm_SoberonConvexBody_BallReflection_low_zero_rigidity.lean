-- Prove2me | Theorems.hex_aa.hex_b2.Thm_SoberonConvexBody_BallReflection_low_zero_rigidity
-- name    : SoberonConvexBody.BallReflection.low_zero_rigidity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:51.203221+00:00
-- url     : https://prove2.me/theorems/aab23858-008d-4ac2-820a-664b276250b0
-- title:
--   Ball Reflection: low zero rigidity
-- statement:
--   The Ball Reflection construction uses the low zero rigidity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L370-L385
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L370-L385

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.low_zero_rigidity (c : HyperplaneCfg) (hc : UnitCfg c)
    (hz : forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 -> walsh ballMeasure c I=0) :
    (forall i, c.offset i=0) ∧ IsONFrame c.normal := by sorry
