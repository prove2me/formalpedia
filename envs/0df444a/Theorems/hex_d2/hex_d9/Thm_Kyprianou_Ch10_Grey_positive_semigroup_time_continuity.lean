-- Prove2me | Theorems.hex_d2.hex_d9.Thm_Kyprianou_Ch10_Grey_positive_semigroup_time_continuity
-- name    : Kyprianou.Ch10.Grey.positive_semigroup_time_continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:35:15.68027+00:00
-- url     : https://prove2.me/theorems/d2d922f1-22e5-5a59-9b65-3a65508115eb
-- title:
--   A monotone composition semigroup is continuous in time at positive parameters
-- statement:
--   Right continuity follows from composition at zero. On the left, bracket the space parameter and apply the same continuity at zero to both bounds.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.positive_semigroup_time_continuity
    (u : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (h0 : ∀ θ, u 0 θ = θ)
    (hS : ∀ t s θ, u (t+s) θ = u t (u s θ))
    (hM : ∀ t, Monotone (u t))
    (hθ : ∀ t θ, 0 < θ → ContinuousAt (u t) θ)
    (ht0 : ∀ θ, 0 < θ → Tendsto (fun s => u s θ) (nhds 0) (nhds θ))
    (θ : ℝ≥0) (hp : 0 < θ) :
    Continuous (fun s => u s θ) := by sorry
