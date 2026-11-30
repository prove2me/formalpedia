-- Prove2me | Theorems.hex_ad.hex_6d.Thm_SoberonConvexBody_ShellBounds_measurableSet_radialSet
-- name    : SoberonConvexBody.ShellBounds.measurableSet_radialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:40.157579+00:00
-- url     : https://prove2.me/theorems/ad6d404f-6224-524b-b05e-0d3798ed12cf
-- title:
--   Shell Bounds: measurable Set radial Set
-- statement:
--   The Shell Bounds construction uses the measurable Set radial Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L107-L110
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L107-L110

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

theorem SoberonConvexBody.ShellBounds.measurableSet_radialSet (tau eps : Real) : MeasurableSet (radialSet tau eps) := by sorry
