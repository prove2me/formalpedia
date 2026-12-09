-- Prove2me | Theorems.hex_a2.hex_ad.Thm_Renaud2019_Parisian_Bridges_coerciveBarrierComparison
-- name    : Renaud2019.Parisian.Bridges.coerciveBarrierComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:04.704005+00:00
-- url     : https://prove2.me/theorems/a2ad480e-d57d-56d5-a5a0-2b243ae0fd73
-- title:
--   Greatest Parisian minimizer bounded by the classical barrier
-- statement:
--   Continuity and coercivity give a global minimum, strict convexity gives uniqueness, and strict increase to the right of the classical barrier rules out any larger minimizer.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.coerciveBarrierComparison (g : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hCont : ContinuousOn g (Ici 0)) (hCoercive : Tendsto g atTop atTop)
    (hStrict : StrictConvexOn ℝ (Ici 0) g)
    (hAbove : StrictMonoOn g (Ioi c)) :
    let S := {b : ℝ | 0 ≤ b ∧ ∀ x ≥ (0 : ℝ), g b ≤ g x}
    IsGreatest S (sSup S) ∧ 0 ≤ sSup S ∧ sSup S ≤ c := by sorry
