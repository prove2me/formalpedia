-- Prove2me | Theorems.hex_92.hex_9e.Thm_Kyprianou_Ch10_LampertiRepair_measurable_zero_splice_clock_from_countable_observations
-- name    : Kyprianou.Ch10.LampertiRepair.measurable_zero_splice_clock_from_countable_observations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:52:31.507491+00:00
-- url     : https://prove2.me/theorems/929edab3-8616-5232-aa4e-b46f68e24f97
-- title:
--   The absorbing zero splice time has a measurable version
-- statement:
--   Take the infimum of rational times at which the measurable population readout is zero. Rational density recovers the exact endogenous cutoff.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.measurable_zero_splice_clock_from_countable_observations {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ≥0∞) (hH : ∀ t, Measurable (H t))
    (L : Ω → ℝ≥0∞)
    (hL : ∀ᵐ w ∂P, ∀ t : ℝ≥0, H t w = 0 ↔ L w ≤ (t : ℝ≥0∞)) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ ∀ᵐ w ∂P, B w = L w := by sorry
