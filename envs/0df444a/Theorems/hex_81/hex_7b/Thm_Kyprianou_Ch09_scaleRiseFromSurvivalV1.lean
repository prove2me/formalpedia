-- Prove2me | Theorems.hex_81.hex_7b.Thm_Kyprianou_Ch09_scaleRiseFromSurvivalV1
-- name    : Kyprianou.Ch09.scaleRiseFromSurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:00.996817+00:00
-- url     : https://prove2.me/theorems/817b37d5-4545-54b0-9d1d-9e973b7ee0a0
-- title:
--   A positive-drift survival scale rises beyond every finite point
-- statement:
--   A function proportional to increasing survival probabilities is nondecreasing and rises beyond every finite positive reserve if ultimate survival tends to one but ruin has positive probability at every reserve.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch09.scaleRiseFromSurvivalV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → Set Ω) (W : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hA : Monotone A)
    (hm : ∀ x : ℝ, 0 ≤ x → NullMeasurableSet (A x) P)
    (hFull : ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ A (n : ℝ))
    (hRuin : ∀ x : ℝ, 0 ≤ x → 0 < P (A x)ᶜ)
    (hLaw : ∀ x : ℝ, 0 ≤ x → (P (A x)).toReal = c * W x) :
    MonotoneOn W (Ici 0) ∧ ∀ x > 0, ∃ y, x < y ∧ W x < W y := by sorry
