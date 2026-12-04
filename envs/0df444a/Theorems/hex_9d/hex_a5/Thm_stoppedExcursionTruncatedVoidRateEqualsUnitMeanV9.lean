-- Prove2me | Theorems.hex_9d.hex_a5.Thm_stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9
-- name    : stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:40:53.487269+00:00
-- url     : https://prove2.me/theorems/9da55e38-ca77-548e-97f8-17dcaaea6354
-- title:
--   Excursion void rate equals the expected mark count in a surviving unit window
-- statement:
--   For each measurable lifetime-truncated mark class, the exponential void rate is precisely its expected count in a unit window conditioned on survival.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Theorems.hex_0d.hex_1e.Thm_consistentSimpleWindowVoidProbabilityV9
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9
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
    ∃ r : ℝ, 0 ≤ r ∧
      (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q 1) = ENNReal.ofReal r ∧
      ∀ t : NNReal,
        Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
          ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by sorry
