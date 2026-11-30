-- Prove2me | Theorems.hex_4a.hex_d2.Thm_SoberonConvexBody_supportBody_symmDiff_linearRadialSet_le
-- name    : SoberonConvexBody.supportBody_symmDiff_linearRadialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:41.117899+00:00
-- url     : https://prove2.me/theorems/4ad25f12-1767-5a03-a0b0-4b8f3e108c6b
-- title:
--   Soberon Convex Body: support Body symm Diff linear Radial Set le
-- statement:
--   The Wulff body differs from the first-order radial model by only
--   `O(eps^2)` volume.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L278-L288
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L278-L288

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.supportBody_symmDiff_linearRadialSet_le
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps)
    (houter : supportBody tau eps ⊆ linearRadialSet tau eps) :
    volume.real (symmDiff (supportBody tau eps) (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
