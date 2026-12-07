-- Prove2me | Theorems.hex_c2.hex_54.Thm_Kyprianou_Ch10_Bridges_clamped_clock_measurable_in_history
-- name    : Kyprianou.Ch10.Bridges.clamped_clock_measurable_in_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:08:21.177483+00:00
-- url     : https://prove2.me/theorems/c2542f00-8c25-545c-8314-d5265df085f2
-- title:
--   A clock clamped at the observation time is measurable in the history
-- statement:
--   Strict sublevel events up to the horizon use the prior observed histories; those above it hold everywhere.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.clamped_clock_measurable_in_history
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (r : ℝ≥0) :
    @Measurable Ω ℝ≥0∞ (F r) inferInstance (fun w => min (σ w) (r : ℝ≥0∞)) := by sorry
