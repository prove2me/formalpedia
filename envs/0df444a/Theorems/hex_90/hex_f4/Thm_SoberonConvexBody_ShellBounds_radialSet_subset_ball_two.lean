-- Prove2me | Theorems.hex_90.hex_f4.Thm_SoberonConvexBody_ShellBounds_radialSet_subset_ball_two
-- name    : SoberonConvexBody.ShellBounds.radialSet_subset_ball_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:14.535122+00:00
-- url     : https://prove2.me/theorems/90f479db-64ad-53b3-b1de-4a50512f1e80
-- title:
--   Shell Bounds: radial Set subset ball two
-- statement:
--   The Shell Bounds construction uses the radial Set subset ball two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L213-L235
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L213-L235

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.radialSet_subset_ball_two (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B) :
    radialSet tau eps ⊆ Metric.closedBall (0 : E4) 2 := by sorry
