-- Prove2me | Theorems.hex_73.hex_6d.Thm_Noba2018_Periodic_Bridges_rightSecantOfInfiniteDerivative
-- name    : Noba2018.Periodic.Bridges.rightSecantOfInfiniteDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:21:16.631795+00:00
-- url     : https://prove2.me/theorems/736d0198-2a9e-538d-b52e-d6efc50c2014
-- title:
--   Infinite right secant limit from divergence of the derivatives
-- statement:
--   Use an eventually positive derivative and the mean value theorem to propagate every eventual lower bound to the secant slope.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.rightSecantOfInfiniteDerivative (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ici 0))
    (hlim : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun x : ℝ => (f x-f 0)/x) (𝓝[>] (0 : ℝ)) atTop := by sorry
