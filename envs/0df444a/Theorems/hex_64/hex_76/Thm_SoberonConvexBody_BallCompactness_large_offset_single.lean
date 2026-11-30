-- Prove2me | Theorems.hex_64.hex_76.Thm_SoberonConvexBody_BallCompactness_large_offset_single
-- name    : SoberonConvexBody.BallCompactness.large_offset_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:45.424698+00:00
-- url     : https://prove2.me/theorems/6476a435-58e3-50f9-9309-e13a66a6708d
-- title:
--   Ball Compactness: large offset single
-- statement:
--   The Ball Compactness construction uses the large offset single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L234-L256
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L234-L256

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.large_offset_single (a : E4) (ha : norm a=1) (t : Real) (ht : 2 < |t|) :
    |∫ x, single a t x ∂ballMeasure|=ballVolume := by sorry
