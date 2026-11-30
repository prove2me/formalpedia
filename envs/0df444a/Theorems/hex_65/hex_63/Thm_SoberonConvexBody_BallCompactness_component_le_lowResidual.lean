-- Prove2me | Theorems.hex_65.hex_63.Thm_SoberonConvexBody_BallCompactness_component_le_lowResidual
-- name    : SoberonConvexBody.BallCompactness.component_le_lowResidual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:29.285935+00:00
-- url     : https://prove2.me/theorems/65634fb6-e029-5025-999b-e674a0f94d0a
-- title:
--   Ball Compactness: component le low Residual
-- statement:
--   The Ball Compactness construction uses the component le low Residual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L152-L159
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L152-L159

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.component_le_lowResidual (p : Param) (I : Walsh4.Index)
    (hI : I.Nonempty) (hcard : I.card ≤ 2) :
    |walsh ballMeasure (cfg p) I| ≤ lowResidual p := by sorry
