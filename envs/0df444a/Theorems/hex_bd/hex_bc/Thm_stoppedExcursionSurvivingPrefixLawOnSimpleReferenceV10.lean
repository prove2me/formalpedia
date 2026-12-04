-- Prove2me | Theorems.hex_bd.hex_bc.Thm_stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10
-- name    : stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:40.980168+00:00
-- url     : https://prove2.me/theorems/bdbc4404-933d-59cf-9a80-77c6f86ddbc2
-- title:
--   Surviving marked excursion prefix law equals the reference Poisson law
-- statement:
--   At every finite level H, the entire marked excursion measure up to and including H, conditional on survival beyond H, has the same law as the prefix of any positive-label simple Poisson random measure with the verified finite-excursion intensity. Joint counts on lifetime bands determine each finite random restriction, and increasing bands recover the complete prefix.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
import Theorems.hex_f8.hex_d7.Thm_simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
import Theorems.hex_73.hex_c3.Thm_stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.Projective
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter Function Kyprianou.Ch06
open MeasureTheory Set Filter
open scoped ENNReal
open scoped ENNReal NNReal
open MeasureTheory Set Filter Function

theorem stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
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
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
        ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (hRep : ∀ᵐ w ∂P', ∃ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1) ∧ Set.InjOn Prod.fst A ∧ config' w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ (U : Set ExcursionMarkV2), MeasurableSet U → ∀ δ : NNReal, 0 < δ →
      (∀ b ∈ U, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
      ν U ≠ ⊤ ∧ ∀ s : NNReal, Q s {w | config w {a : E | a.1 ≤ s ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(s:ℝ)))) →
    ∀ H : NNReal, Measure.map (fun w => (config w).restrict {a : E | a.1 ≤ H}) (Q H) =
      Measure.map (fun w => (config' w).restrict {a : E | a.1 ≤ H}) P' := by sorry
