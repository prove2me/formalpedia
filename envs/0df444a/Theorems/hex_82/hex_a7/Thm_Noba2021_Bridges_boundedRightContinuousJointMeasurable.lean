-- Prove2me | Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_boundedRightContinuousJointMeasurable
-- name    : Noba2021.Bridges.boundedRightContinuousJointMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:13:34.918577+00:00
-- url     : https://prove2.me/theorems/82a7ddf7-3f70-5871-8f47-13ced4b18dec
-- title:
--   Right-continuous measurable trajectories are jointly measurable below a fixed time
-- statement:
--   Approximate the time from above by a clipped countable grid and pass to the pointwise limit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Noba2021.Bridges.boundedRightContinuousJointMeasurable {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hM : ∀ t ≤ T, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun p : (Iic T) × Ω => X p.1 p.2) := by sorry
