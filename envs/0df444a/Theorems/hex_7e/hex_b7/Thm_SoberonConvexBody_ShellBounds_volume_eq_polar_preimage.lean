-- Prove2me | Theorems.hex_7e.hex_b7.Thm_SoberonConvexBody_ShellBounds_volume_eq_polar_preimage
-- name    : SoberonConvexBody.ShellBounds.volume_eq_polar_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:36.45514+00:00
-- url     : https://prove2.me/theorems/7eb7acfa-a88b-50b9-90ed-bdbbe06b03dc
-- title:
--   Shell Bounds: volume eq polar preimage
-- statement:
--   Polar coordinates apply to the measure of every measurable ambient set.
--   The only omitted point is the null singleton at the origin.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L32-L69
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L32-L69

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

theorem SoberonConvexBody.ShellBounds.volume_eq_polar_preimage (A : Set E4) (hA : MeasurableSet A) :
    volume A = polarVolume (ambientPolar ⁻¹' A) := by sorry
