-- Prove2me | Theorems.hex_8a.hex_e3.Thm_actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1
-- name    : actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:22:40.765258+00:00
-- url     : https://prove2.me/theorems/8ae3556e-98f7-5e6f-8c1b-74b693286721
-- title:
--   The actual ladder clock has a genuine independently killed stopped companion
-- statement:
--   The completed actual stopped inverse ladder has exactly the same raw lifetime and coordinate law as a genuine bivariate subordinator with a normalized start, independent lifetime and a sigma-finite joint Lévy measure with no atom at the origin.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_c5.hex_21.Thm_actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_dc.hex_f2.Thm_exactActualStoppedLadderModelHasGenuineJointTripletV1
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch05_bivariateLevyMeasureSigmaFiniteV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

theorem actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let Ωc := NullMeasurableSpace Ω P
    let Xc (t : NNReal) (w : Ωc) := X t w
    let Fc (t : NNReal) : MeasurableSpace Ωc := F t
    let Lc (t : NNReal) (w : Ωc) := L t w
    let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
    let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then (inverseLocalTime Lc s w,
        (runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal) else (⊤,⊤)
    IsRealLevyProcess P.completion Xc ∧ IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc ∧
      Measurable D ∧ Measurable A ∧
      ∃ (Γ : Type) (mΓ : MeasurableSpace Γ),
        letI : MeasurableSpace Γ := mΓ
        ∃ (Q : Measure Γ) (Z : NNReal → Γ → NNReal × NNReal)
            (E : Γ → WithTop NNReal) (η dT dH : ℝ) (ν : Measure (ℝ × ℝ))
            (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
            if (s:WithTop NNReal) < E w then
              (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
          IsBivariateSubordinator Q Z ∧
          (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧ Measurable B ∧ 0 ≤ η ∧
          IndepFun E (fun w s => Z s w) Q ∧
          (∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
            ENNReal.ofReal (Real.exp (-η*(t:ℝ)))) ∧
          Measure.map (fun w => (D w,A w)) P.completion = Measure.map (fun w => (E w,B w)) Q ∧
          Measure.map A P.completion = Measure.map B Q ∧
          ν {(0,0)} = 0 ∧ SigmaFinite ν ∧
          Kyprianou.Ch05.IsKilledBivariateSubordinator Q
            (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν := by sorry
