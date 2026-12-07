-- Prove2me | Theorems.hex_bf.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_stopped_state_measurable
-- name    : Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:27:34.022227+00:00
-- url     : https://prove2.me/theorems/bf16f6b8-0e20-52a5-a65d-5c5f466b0f3b
-- title:
--   The clock and observed finite state are measurable at the actual stopping time
-- statement:
--   Every finite slice equals a history-measurable capped observation; the infinite clock has a fixed state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable {Ω V : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
    {F : Filtration ℝ≥0 m} (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ)
    (X : ℝ≥0 → Ω → V) (default : V)
    (hCap : ∀ r : ℝ≥0, Measurable[F r] (fun w => X (min (θ w) (r : ℝ≥0∞)).toNNReal w)) :
    Measurable[hθ.measurableSpace] (fun w =>
      (θ w, if θ w = ⊤ then default else X (θ w).toNNReal w)) := by sorry
