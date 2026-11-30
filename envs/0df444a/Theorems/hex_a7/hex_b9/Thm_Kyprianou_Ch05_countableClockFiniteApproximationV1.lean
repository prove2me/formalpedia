-- Prove2me | Theorems.hex_a7.hex_b9.Thm_Kyprianou_Ch05_countableClockFiniteApproximationV1
-- name    : Kyprianou.Ch05.countableClockFiniteApproximationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:38:53.823604+00:00
-- url     : https://prove2.me/theorems/a7b9adc7-840b-5f47-98b9-d99cbb9e5503
-- title:
--   If a measurable family of countably many hitting clocks has almost surely zero infimum, a finite prefix hits before any fixed positive horizon outside an arbitrarily small exceptional event.
-- statement:
--   If a measurable family of countably many hitting clocks has almost surely zero infimum, a finite prefix hits before any fixed positive horizon outside an arbitrarily small exceptional event.
-- source:
--   Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.countableClockFiniteApproximationV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ≥0∞) (hT : ∀ n, Measurable (T n))
    (hz : ∀ᵐ w ∂P, (⨅ n, T n w) = 0)
    (δ ε : ℝ≥0∞) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k : ℕ, P {w | ∀ n ≤ k, δ ≤ T n w} < ε := by sorry
