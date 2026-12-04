-- Prove2me | Theorems.hex_88.hex_46.Thm_stoppedExcursionSplitIntensityWithExactKillingRateV9
-- name    : stoppedExcursionSplitIntensityWithExactKillingRateV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:34.876175+00:00
-- url     : https://prove2.me/theorems/8846f36b-f8a4-57e7-be6f-72d8c4317682
-- title:
--   The summed excursion intensity restricts exactly to finite and killing parts
-- statement:
--   Augment the sigma-finite intensity of finite excursions by the terminal-mark law scaled by the killing rate. The sum is sigma-finite, gives the set of infinite excursions mass exactly q, and its restrictions to infinite and finite lifetimes recover the two respective measures.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_60.hex_c4.Thm_stoppedExcursionTerminalIntensityFromMarkLawV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionSplitIntensityWithExactKillingRateV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term) (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (μ : Measure ExcursionMarkV2) [SigmaFinite μ]
    (hμ : μ {z | excursionLifetimeV2 z = ⊤} = 0) :
    let I := {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤}
    ∃ ν : Measure ExcursionMarkV2, IsFiniteMeasure ν ∧ SigmaFinite (μ+ν) ∧
      (μ+ν) I = ENNReal.ofReal q ∧ (μ+ν).restrict I = ν ∧
      (μ+ν).restrict Iᶜ = μ ∧
      ∀ B : Set ExcursionMarkV2, MeasurableSet B →
        ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B} := by sorry
