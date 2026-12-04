-- Prove2me | Theorems.hex_a6.hex_ab.Thm_stoppedExcursionIntensitySplitV9
-- name    : stoppedExcursionIntensitySplitV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:19:25.096043+00:00
-- url     : https://prove2.me/theorems/a6ab2862-5c43-5c64-945c-a2c39c14dae4
-- title:
--   Splitting excursion intensity into finite and lethal marks
-- statement:
--   The finite and lethal mark intensities have disjoint supports; their sum has the prescribed killing rate.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_60.hex_c4.Thm_stoppedExcursionTerminalIntensityFromMarkLawV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Theorems.hex_b7.hex_91.Thm_stoppedExcursionFiniteMarkIntensityV9
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
open MeasureTheory Filter Function Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionIntensitySplitV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧ excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite)) :
    let I := {a : ExcursionMarkV2 | excursionLifetimeV2 a = ⊤}
    let Q (t : NNReal) := (P {w | (t:WithTop NNReal) < life w})⁻¹ • P.restrict {w | (t:WithTop NNReal) < life w}
    MeasurableSet I ∧ ∃ (νf νk : Measure ExcursionMarkV2),
      SigmaFinite νf ∧ IsFiniteMeasure νk ∧ νf I = 0 ∧ νk Iᶜ = 0 ∧
      νk univ = ENNReal.ofReal q ∧ (νf+νk) I = ENNReal.ofReal q ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B →
        νk B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B}) ∧
      (∀ (B : Set ExcursionMarkV2), MeasurableSet B →
        ∀ δ : NNReal, 0 < δ → (∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
        νf B ≠ ⊤ ∧ ∀ t : NNReal,
          Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
            ENNReal.ofReal (Real.exp (-(νf B).toReal * (t:ℝ)))) := by sorry
