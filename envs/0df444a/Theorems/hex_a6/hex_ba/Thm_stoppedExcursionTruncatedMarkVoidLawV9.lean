-- Prove2me | Theorems.hex_a6.hex_ba.Thm_stoppedExcursionTruncatedMarkVoidLawV9
-- name    : stoppedExcursionTruncatedMarkVoidLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:33:14.174001+00:00
-- url     : https://prove2.me/theorems/a6bac988-58f5-5e81-a98c-470853c078ea
-- title:
--   The normalized excursion void law on each lifetime truncation is exponential
-- statement:
--   For any measurable mark class with lifetime uniformly bounded below, the no-excursion probability across a surviving local-time window is exponential in its length.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
import Theorems.hex_0d.hex_1e.Thm_consistentSimpleWindowVoidProbabilityV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionTruncatedMarkVoidLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (B : Set ExcursionMarkV2) (hB : MeasurableSet B)
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) :
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : NNReal,
      Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
        ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by sorry
