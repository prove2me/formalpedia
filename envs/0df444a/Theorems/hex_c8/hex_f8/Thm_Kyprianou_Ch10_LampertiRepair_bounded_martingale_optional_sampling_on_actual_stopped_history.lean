-- Prove2me | Theorems.hex_c8.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_bounded_martingale_optional_sampling_on_actual_stopped_history
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_martingale_optional_sampling_on_actual_stopped_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:25:30.157057+00:00
-- url     : https://prove2.me/theorems/c8f808c7-087d-5384-8f3c-71bf3330acf5
-- title:
--   Bounded optional sampling holds under every event in the actual earlier stopped history
-- statement:
--   Switch to the later stop only on the tested event. The switched time is a stopping time by the slices of the earlier history; subtract the unchanged complement from the two bounded expectations.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.bounded_martingale_optional_sampling_on_actual_stopped_history
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (σ τ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (hστ : ∀ w, σ w ≤ τ w) (T : ℝ≥0) (hT : ∀ w, τ w ≤ T)
    (B : Ω → ℝ) (hB : Integrable B P)
    (hDom : ∀ᵐ w ∂P, ∀ t ≤ T+1, ‖M t w‖ ≤ B w)
    (A : Set Ω) (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, M (σ w) w ∂P) = ∫ w in A, M (τ w) w ∂P := by sorry
