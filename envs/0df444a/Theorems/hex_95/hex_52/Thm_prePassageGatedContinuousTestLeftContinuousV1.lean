-- Prove2me | Theorems.hex_95.hex_52.Thm_prePassageGatedContinuousTestLeftContinuousV1
-- name    : prePassageGatedContinuousTestLeftContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:05:10.618497+00:00
-- url     : https://prove2.me/theorems/9552e69d-7828-5064-80c8-5d720e1feead
-- title:
--   The gated pre-crossing payoff is left-continuous
-- statement:
--   The product-coordinate test of the elapsed time from the last selected epoch, that epoch, the proposed overshoot, the pre-jump undershoot and the undershoot of the pre-jump high has left limits equal to its value at positive times. The payoff is gated by there being no earlier strict upcrossing.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem prePassageGatedContinuousTestLeftContinuousV1
    (f fLeft : NNReal → Real) (A : Set NNReal) (h0 : 0 ∈ A)
    (t : NNReal) (ht : 0 < t)
    (hLeft : Tendsto fLeft (nhdsWithin t (Iio t)) (nhds (fLeft t)))
    (hb : BddAbove {a : Real | ∃ s : NNReal, s < t ∧ f s = a})
    (x z : Real) (test : Real × Real × Real × Real × Real → Real)
    (hTest : Continuous test) :
    let H (u : NNReal) := sSup {a : Real | ∃ s : NNReal, s < u ∧ f s = a}
    let G (u : NNReal) := sSup {s : NNReal | s ∈ A ∧ s < u}
    let W (u : NNReal) := if ∀ s < u, f s ≤ x then
      test ((u : Real) - (G u : Real), (G u : Real), fLeft u + z - x, x - fLeft u, x - H u) else 0
    Tendsto W (nhdsWithin t (Iio t)) (nhds (W t)) := by sorry
