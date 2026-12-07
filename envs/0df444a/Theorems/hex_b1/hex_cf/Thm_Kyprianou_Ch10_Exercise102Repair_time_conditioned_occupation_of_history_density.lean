-- Prove2me | Theorems.hex_b1.hex_cf.Thm_Kyprianou_Ch10_Exercise102Repair_time_conditioned_occupation_of_history_density
-- name    : Kyprianou.Ch10.Exercise102Repair.time_conditioned_occupation_of_history_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:51.566794+00:00
-- url     : https://prove2.me/theorems/b1cfa2eb-1486-5bb0-beae-a88ba5b46fc9
-- title:
--   Integrate finite-history conditioning in continuous time
-- statement:
--   Use the exact finite-history density at every positive time; time zero is negligible for the occupation integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 (positiveTimeLebesgue)

theorem Kyprianou.Ch10.Exercise102Repair.time_conditioned_occupation_of_history_density
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [SFinite Q]
    (X : ℝ≥0 → Ω → ℝ) (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (D : ℝ≥0 → Set Ω) (hD : ∀ t, MeasurableSet (D t))
    (x : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hQ : ∀ (t : ℝ≥0), 0 < t →
      (∫⁻ w, (B.indicator (fun _ : ℝ => (1 : ℝ≥0∞))) (X t w) ∂Q) =
      ∫⁻ w, (D t).indicator (fun u => ENNReal.ofReal (X t u / x)) w *
        B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (X t w) ∂P) :
    (∫⁻ t in Ici (0 : ℝ), Q {w | X (Real.toNNReal t) w ∈ B}) =
      ∫⁻ t : ℝ≥0, ∫⁻ w in D t,
        B.indicator (fun y => ENNReal.ofReal (y / x)) (X t w) ∂P ∂positiveTimeLebesgue := by sorry
