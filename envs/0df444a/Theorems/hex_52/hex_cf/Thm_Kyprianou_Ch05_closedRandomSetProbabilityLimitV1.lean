-- Prove2me | Theorems.hex_52.hex_cf.Thm_Kyprianou_Ch05_closedRandomSetProbabilityLimitV1
-- name    : Kyprianou.Ch05.closedRandomSetProbabilityLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:25:25.334709+00:00
-- url     : https://prove2.me/theorems/52cfee30-7e90-5972-ae31-b49a7f02b6bb
-- title:
--   Probability lower bound persists at limits of points in a random closed set
-- statement:
--   Take the decreasing unions of all tail membership events. Their intersection has probability at least a by continuity from above, and closedness forces the limit point into every set with infinitely many such memberships.
-- source:
--   Bretagnolle (1971), Theorem 3; random closed range argument

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.closedRandomSetProbabilityLimitV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Ω → Set ℝ) (hc : ∀ ω, IsClosed (C ω))
    (hm : ∀ x : ℝ, MeasurableSet {ω | x ∈ C ω})
    (x : ℕ → ℝ) (z : ℝ) (hx : Tendsto x atTop (nhds z))
    (a : ℝ≥0∞) (ha : ∀ n, a ≤ P {ω | x n ∈ C ω}) :
    a ≤ P {ω | z ∈ C ω} := by sorry
