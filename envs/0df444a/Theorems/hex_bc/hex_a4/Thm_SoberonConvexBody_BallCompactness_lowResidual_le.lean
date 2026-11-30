-- Prove2me | Theorems.hex_bc.hex_a4.Thm_SoberonConvexBody_BallCompactness_lowResidual_le
-- name    : SoberonConvexBody.BallCompactness.lowResidual_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:29.892133+00:00
-- url     : https://prove2.me/theorems/bca4b234-db94-5d9a-8d4f-d88dc9e7a260
-- title:
--   Ball Compactness: low Residual le
-- statement:
--   The Ball Compactness construction uses the low Residual le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L161-L172
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L161-L172

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.lowResidual_le (p : Param) (b : Real) (hb : 0 ≤ b)
    (h : forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 -> |walsh ballMeasure (cfg p) I| ≤ b) :
    lowResidual p ≤ 16*b := by sorry
