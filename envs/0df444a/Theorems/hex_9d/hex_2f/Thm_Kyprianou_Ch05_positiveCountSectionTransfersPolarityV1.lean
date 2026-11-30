-- Prove2me | Theorems.hex_9d.hex_2f.Thm_Kyprianou_Ch05_positiveCountSectionTransfersPolarityV1
-- name    : Kyprianou.Ch05.positiveCountSectionTransfersPolarityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:36:35.907556+00:00
-- url     : https://prove2.me/theorems/9d2f9411-584b-4dee-956d-6dcce30b58ab
-- title:
--   Positive count-one sections transfer zero polarity to any level
-- statement:
--   If the perturbed process never returns to zero, almost every section of its zero-hit event has zero measure. A positive-time hit of x by the original path supplies a positive-measure count-one section, contradicting this. No measurable selection of the original hitting time is needed.
-- source:
--   Bretagnolle (1971), Theorem 3; Poisson perturbation argument

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.NNReal.Defs
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveCountSectionTransfersPolarityV1
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Λ → ℕ) (x : ℝ)
    (hOne : ∀ t : ℝ≥0, 0 < t → 0 < Q {v | N t v = 1})
    (hZero : (P.prod Q) {w : Ω × Λ |
      ∃ t : ℝ≥0, 0 < t ∧ X t w.1 - x * (N t w.2 : ℝ) = 0} = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by sorry
