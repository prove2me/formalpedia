-- Prove2me | Theorems.hex_66.hex_66.Thm_SoberonConvexBody_supportBody_walsh_radialSet_le
-- name    : SoberonConvexBody.supportBody_walsh_radialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:33.429794+00:00
-- url     : https://prove2.me/theorems/66669084-07ed-5422-a2e6-ca12d000c15f
-- title:
--   Soberon Convex Body: support Body walsh radial Set le
-- statement:
--   Under common quantitative bounds, every Walsh coefficient of the Wulff
--   body and of Soberon's exact radial body differs by `O(eps^2)`.  Thus all
--   first-order calculations may be performed on the exact radial model and then
--   transported to the convex Wulff body.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L264-L311
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L264-L311

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.supportBody_walsh_radialSet_le
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hDL : L^2 / 8 ≤ D) (hDM : M^2 ≤ D)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (supportMeasure tau eps) c I -
      walsh (radialMeasure tau eps) c I| ≤
      256 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
