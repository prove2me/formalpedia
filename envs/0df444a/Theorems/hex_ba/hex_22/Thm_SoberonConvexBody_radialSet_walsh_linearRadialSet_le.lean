-- Prove2me | Theorems.hex_ba.hex_22.Thm_SoberonConvexBody_radialSet_walsh_linearRadialSet_le
-- name    : SoberonConvexBody.radialSet_walsh_linearRadialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:01.549544+00:00
-- url     : https://prove2.me/theorems/ba222744-7a11-4308-b73f-175cf3429c2e
-- title:
--   Soberon Convex Body: radial Set walsh linear Radial Set le
-- statement:
--   Every Walsh coefficient of the exact radial body differs from that of the
--   linear radial model by `O(eps^2)`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L194-L234
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L194-L234

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.radialSet_walsh_linearRadialSet_le
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D) (hDM : M^2 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (radialMeasure tau eps) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I| ≤
      128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
