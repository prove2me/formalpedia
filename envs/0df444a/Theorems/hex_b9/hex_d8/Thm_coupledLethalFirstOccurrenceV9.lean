-- Prove2me | Theorems.hex_b9.hex_d8.Thm_coupledLethalFirstOccurrenceV9
-- name    : coupledLethalFirstOccurrenceV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:12:23.2482+00:00
-- url     : https://prove2.me/theorems/b9d88efb-e0b4-5e74-94ae-9806ca903eed
-- title:
--   A measurable first lethal excursion with the joint law of the actual killing time and mark
-- statement:
--   On a reference Poisson measure of lethal marks, construct the first lethal point with the correct cemetery convention at zero rate. Its measurable time and mark satisfy the exact survival and first-mark race conditions, depend only on the lethal restriction for every joint test, and reproduce the original terminal-mark law multiplied by the exponential survival probability at every deterministic horizon.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Theorems.hex_18.hex_48.Thm_Kyprianou_Ch06_markedPoissonFirstArrivalSurvivalAndRestriction
import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIndependence
import Theorems.hex_8d.hex_42.Thm_abstractPoissonFiniteDisjointCountsV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Theorems.hex_79.hex_62.Thm_finiteAtomicRectangleCountsAreMarkedPoissonV9
import Theorems.hex_a4.hex_9d.Thm_firstLocallyFiniteMarkDetectedByCountableRacesV9
import Theorems.hex_5b.hex_90.Thm_zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem coupledLethalFirstOccurrenceV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term)
    (q : ℝ) (hq : 0 ≤ q) (hZero : q = 0 → ∀ᵐ w ∂P, term w = none)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (ν : Measure ExcursionMarkV2) [IsFiniteMeasure ν]
    (hMass : ν univ = ENNReal.ofReal q)
    (hν : ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B})
    (τ : Measure NNReal) [SFinite τ] (hτ : ∀ s t : NNReal, s ≤ t → τ (Ioc s t) = (↑(t-s):ENNReal))
    (R : Measure W) [IsProbabilityMeasure R] (N : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod ν) N)
    (hAtoms : ∀ᵐ w ∂ R, ∃ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2), Measurable L ∧ Measurable J ∧
      (∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ N w (Ioc 0 t ×ˢ I) = 0) ∧
        (J w = none ↔ L w = ⊤) ∧
        (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
          N w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ N w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        ∃ H : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet H ∧
          {w | (t:WithTop NNReal) < L w ∧ J w ∈ C} =ᵐ[R] N ⁻¹' H) ∧
      (∀ (t : NNReal) (C : Set (Option ExcursionMarkV2)), MeasurableSet C →
        R {w | (t : WithTop NNReal) < L w ∧ J w ∈ C} =
          ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * P {w | term w ∈ C}) := by sorry
