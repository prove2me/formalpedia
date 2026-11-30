-- Prove2me | Theorems.hex_8a.hex_db.Thm_Kyprianou_Ch05_rateOneRealPoissonCountExistsV1
-- name    : Kyprianou.Ch05.rateOneRealPoissonCountExistsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:26:25.298973+00:00
-- url     : https://prove2.me/theorems/8adb34e9-3f8f-4914-8497-5765313527b8
-- title:
--   Existence of a measurable real-valued rate-one Poisson counting Lévy process
-- statement:
--   A rate-one counting process exists with real-valued Lévy paths, measurable natural-valued coordinates, almost surely monotone paths, and strictly positive one-count probabilities at every positive time.
-- source:
--   Kyprianou (2006), Section 1.2.1; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.rateOneRealPoissonCountExistsV1 :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (N : ℝ≥0 → Λ → ℕ),
      IsLevyProcess (fun t w => (N t w : ℝ)) Q ∧
      (∀ t, Measurable (N t)) ∧
      (∀ᵐ w ∂Q, Monotone (fun t => N t w)) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < Q {w | N t w = 1}) := by sorry
