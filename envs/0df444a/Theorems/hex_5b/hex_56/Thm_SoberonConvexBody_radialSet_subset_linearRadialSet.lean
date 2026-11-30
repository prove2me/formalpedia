-- Prove2me | Theorems.hex_5b.hex_56.Thm_SoberonConvexBody_radialSet_subset_linearRadialSet
-- name    : SoberonConvexBody.radialSet_subset_linearRadialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:11.955028+00:00
-- url     : https://prove2.me/theorems/5b563914-2373-58a1-b1fa-788ce1b3f63b
-- title:
--   Soberon Convex Body: radial Set subset linear Radial Set
-- statement:
--   The exact radial body is contained in the first-order linear radial body.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L96-L123
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L96-L123

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.radialSet_subset_linearRadialSet
    {tau eps M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1) :
    radialSet tau eps ⊆ linearRadialSet tau eps := by sorry
