-- Prove2me | Theorems.hex_a8.hex_63.Thm_Kyprianou_Ch04_exercise45CutoffWeightBorelV1
-- name    : Kyprianou.Ch04.exercise45CutoffWeightBorelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:06:49.424397+00:00
-- url     : https://prove2.me/theorems/a8639f62-384b-447b-b898-62c6053f936a
-- title:
--   Measurable positive and negative marked jump functionals
-- statement:
--   Measurable positive and negative marked jump functionals
-- source:
--   Kyprianou Exercise 4.5, original-space reconstruction

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Positive and negative retained jump masses admit measurable path functionals. -/
theorem Kyprianou.Ch04.exercise45CutoffWeightBorelV1 (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    ∃ G H : (NNReal → ℝ) → ℝ≥0∞, Measurable G ∧ Measurable H ∧
      ∀ f : NNReal → ℝ,
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l)) →
        G f = ∑' s : Ioc (0 : NNReal) T,
          ENNReal.ofReal (if f s - leftLim f s ∈ B then f s - leftLim f s else 0) ∧
        H f = ∑' s : Ioc (0 : NNReal) T,
          ENNReal.ofReal (if f s - leftLim f s ∈ B then -(f s - leftLim f s) else 0) := by
  sorry
