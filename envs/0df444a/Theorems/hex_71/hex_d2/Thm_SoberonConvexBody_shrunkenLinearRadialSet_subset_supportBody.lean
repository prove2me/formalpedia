-- Prove2me | Theorems.hex_71.hex_d2.Thm_SoberonConvexBody_shrunkenLinearRadialSet_subset_supportBody
-- name    : SoberonConvexBody.shrunkenLinearRadialSet_subset_supportBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:44.972322+00:00
-- url     : https://prove2.me/theorems/71d2fa2f-48b9-4e5a-b57e-711ce4c4200d
-- title:
--   Soberon Convex Body: shrunken Linear Radial Set subset support Body
-- statement:
--   Quantitative inner inclusion.  It is the key point at which convexity and
--   first-order radial behavior of the Wulff body are connected.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L119-L180
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L119-L180

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.shrunkenLinearRadialSet_subset_supportBody
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (hD : L^2 / 8 ≤ D)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8) :
    shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps := by sorry
