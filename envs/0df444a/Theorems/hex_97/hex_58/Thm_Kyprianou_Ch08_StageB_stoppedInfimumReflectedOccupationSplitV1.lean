-- Prove2me | Theorems.hex_97.hex_58.Thm_Kyprianou_Ch08_StageB_stoppedInfimumReflectedOccupationSplitV1
-- name    : Kyprianou.Ch08.StageB.stoppedInfimumReflectedOccupationSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:39:05.691231+00:00
-- url     : https://prove2.me/theorems/97583b0c-48f3-5b83-b81c-65f02b4f47c4
-- title:
--   Discounted infimum-reflected occupation split at a restart time
-- statement:
--   When an infimum-reflected Lévy path restarts from a prescribed height at an extended stopping time, its unrestricted occupation is the sum of the pre-stop occupation measure and the unrestricted post-stop occupation times the mean stopped discount. A prior support constraint carries to the pre-stop measure.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceJointMeasurableInfimumReflectionVersionV1
import Theorems.hex_ac.hex_9a.Thm_Kyprianou_Ch08_StageB_probabilityClockOccupationMeasurePrePostSplitV1
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Theorems.hex_fa.hex_b4.Thm_Kyprianou_Ch08_StageB_postStopOccupationAtNormalizedDiscountClockV1
import Theorems.hex_aa.hex_87.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumOccupationLIntegralFactorV1
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.stoppedInfimumReflectedOccupationSplitV1 (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration ℝ≥0 m) (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (q x z : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hz : 0 ≤ z) (C : Set ℝ) (hC : MeasurableSet C)
    (hSuppSource : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → reflectAtInf X x t ω ∈ C)
    (hRestartSource : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ t : ℝ≥0,
      reflectAtInf X x (r+t) ω = reflectAtInf (fun s w => X (r+s) w - X r w) z t ω)
    (Vz : Measure ℝ) (hVz : IsResolvent P (reflectAtInf X z) q Vz) :
    Integrable (fun ω => discountedAt q (τ ω)) P ∧
    ∃ U : Measure ℝ,
      (∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | (t : WithTop ℝ≥0) < τ ω ∧ reflectAtInf X x t ω ∈ B} ∂positiveTimeLebesgue) ∧
      U Set.univ < ⊤ ∧ U Cᶜ = 0 ∧
      ∀ B : Set ℝ, MeasurableSet B →
        (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | reflectAtInf X x t ω ∈ B} ∂positiveTimeLebesgue) =
          U B + ENNReal.ofReal (∫ ω, discountedAt q (τ ω) ∂P) * Vz B := by sorry
