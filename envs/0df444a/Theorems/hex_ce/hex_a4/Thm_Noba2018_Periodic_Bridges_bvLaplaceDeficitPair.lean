-- Prove2me | Theorems.hex_ce.hex_a4.Thm_Noba2018_Periodic_Bridges_bvLaplaceDeficitPair
-- name    : Noba2018.Periodic.Bridges.bvLaplaceDeficitPair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:23:46.924438+00:00
-- url     : https://prove2.me/theorems/cea475fc-b7dd-5431-ad08-4688dd77f603
-- title:
--   Uniform Laplace comparison for a diverging bounded-variation deficit
-- statement:
--   Use the asymptotically linear denominator and monotone divergent numerator to get the pair bound and large-rate growth.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bvLaplaceDeficitPair (N D : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hN : MonotoneOn N (Ioi 0)) (hNlim : Tendsto N atTop atTop)
    (hD : Tendsto (fun θ : ℝ => D θ/θ) atTop (𝓝 d)) :
    let A : ℝ → ℝ := fun θ => N θ/(θ*D θ)
    (∀ᶠ θ : ℝ in atTop, (1/4096)*A θ ≤ A (16*θ)) ∧
      Tendsto (fun θ : ℝ => θ^2*A θ) atTop atTop := by sorry
