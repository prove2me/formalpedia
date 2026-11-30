-- Prove2me | Theorems.hex_a3.hex_79.Thm_SoberonConvexBody_wulff_scalar_gap
-- name    : SoberonConvexBody.wulff_scalar_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:02.533128+00:00
-- url     : https://prove2.me/theorems/a37978bf-c96e-5771-9939-5e24ffcb9465
-- title:
--   Soberon Convex Body: wulff scalar gap
-- statement:
--   Scalar inequality used in the Wulff/radial comparison.  It is just the
--   identity `d^2 = 2(1-t)` on the unit sphere followed by Young's inequality.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L20-L85
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L20-L85

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.wulff_scalar_gap
    {eps L M D t d a : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hD : L^2 / 8 ≤ D)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hd0 : 0 ≤ d) (hd2 : d^2 = 2 * (1 - t))
    (ha : |a| ≤ L * d + M * (1 - t))
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8) :
    0 ≤ (1 - t) + (eps / 4) * a + D * eps^2 * t := by sorry
