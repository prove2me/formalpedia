-- Prove2me | Theorems.hex_77.hex_1f.Thm_Noba2018_Periodic_Bridges_rightSecantOfFiniteDerivative
-- name    : Noba2018.Periodic.Bridges.rightSecantOfFiniteDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:56:46.4453+00:00
-- url     : https://prove2.me/theorems/771f7801-e11b-5f3f-8cfe-79bbec78799a
-- title:
--   Right secant slope from a positive derivative limit
-- statement:
--   Use mean values at nearby positive reserves; the positive limiting derivative ensures local differentiability.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.rightSecantOfFiniteDerivative (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hc : ContinuousOn f (Ici 0))
    (hlim : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    Tendsto (fun x : ℝ => (f x-f 0)/x) (𝓝[>] (0 : ℝ)) (𝓝 d) := by sorry
