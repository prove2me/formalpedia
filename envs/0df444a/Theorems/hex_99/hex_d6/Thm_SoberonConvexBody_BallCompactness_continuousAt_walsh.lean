-- Prove2me | Theorems.hex_99.hex_d6.Thm_SoberonConvexBody_BallCompactness_continuousAt_walsh
-- name    : SoberonConvexBody.BallCompactness.continuousAt_walsh
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:01.682146+00:00
-- url     : https://prove2.me/theorems/99d68318-34b9-4d69-b47b-a71fec543472
-- title:
--   Ball Compactness: continuous At walsh
-- statement:
--   The Ball Compactness construction uses the continuous At walsh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L61-L88
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L61-L88

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.continuousAt_walsh (p : Param) (hp : UnitCfg (cfg p)) (I : Walsh4.Index) :
    ContinuousAt (fun p : Param => walsh ballMeasure (cfg p) I) p := by sorry
