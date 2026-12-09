-- Prove2me | Theorems.hex_a6.hex_d3.Thm_Renaud2019_Parisian_Bridges_discountedBudgetFromSlidingLimits
-- name    : Renaud2019.Parisian.Bridges.discountedBudgetFromSlidingLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:31.299816+00:00
-- url     : https://prove2.me/theorems/a6d3af4c-265d-54be-a22e-574b88bfdd20
-- title:
--   Discounted budget from sliding limits
-- statement:
--   The discounted budget from sliding limits step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.discountedBudgetFromSlidingLimits (A C E G K : ℕ → ℝ) (a c g k cash : ℝ)
    (hA : Tendsto A atTop (𝓝 a)) (hC : Tendsto C atTop (𝓝 c))
    (hG : Tendsto G atTop (𝓝 g)) (hK : Tendsto K atTop (𝓝 k))
    (hE : Tendsto E atTop (𝓝 0)) (hGK : g+k ≤ 0)
    (hCash : cash ≤ c)
    (hstep : ∀ᶠ n in atTop, C n - A n ≤ G n + K n + E n) :
    cash ≤ a := by sorry
