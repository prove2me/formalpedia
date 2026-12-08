-- Prove2me | Theorems.hex_ad.hex_77.Thm_Noba2018_Periodic_gaussianRootRescaling
-- name    : Noba2018.Periodic.gaussianRootRescaling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:58:52.104489+00:00
-- url     : https://prove2.me/theorems/ad7785e3-f9c9-5a3d-be3e-019384998a17
-- title:
--   gaussian Root Rescaling
-- statement:
--   gaussian Root Rescaling for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Transfer a quadratic exponent limit and its one-order-smaller correction
to the rate-parametrized positive root. The correction scale keeps the sign
of the original Lévy drift, including divergence to infinity. -/

theorem Noba2018.Periodic.gaussianRootRescaling (ψ θ : ℝ → ℝ) (σ q : ℝ) (hσ : 0 < σ)
    (hθ : Tendsto θ atTop atTop)
    (hRoot : ∀ᶠ r in atTop, ψ (θ r) = q+r)
    (hQ : Tendsto (fun s : ℝ => ψ s/s^2) atTop (𝓝 (σ^2/2))) :
    let D (s : ℝ) := (ψ s-(σ^2/2)*s^2)/s
    let B (r : ℝ) := σ*θ r/Real.sqrt (2*r)
    let R (r : ℝ) := σ/Real.sqrt (2*r)*(r-(σ^2/2)*(θ r)^2)
    Tendsto B atTop (𝓝 1) ∧
    (∀ a, Tendsto D atTop (𝓝 a) → Tendsto R atTop (𝓝 a)) ∧
    (Tendsto D atTop atTop → Tendsto R atTop atTop) := by sorry
