-- Prove2me | Theorems.hex_4c.hex_f6.Thm_sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
-- name    : sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T01:06:30.127484+00:00
-- url     : https://prove2.me/theorems/4cf6e413-3cfe-540d-8eb4-3db8e6597f71
-- title:
--   The equal raw stopped law equates selected actual and model overshoots
-- statement:
--   The original Lévy upcrossing and the genuine companion own-height crossing give the same probability for the two selected chronological time coordinates and a strictly positive overshoot threshold.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_12.hex_89.Thm_closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
import Theorems.hex_5a.hex_4e.Thm_strictNewMaximumRecordHasLaterContactsImmediatelyV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_10.hex_2a.Thm_stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
import Theorems.hex_44.hex_ad.Thm_actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
import Theorems.hex_a1.hex_34.Thm_genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
import Theorems.hex_0e.hex_ca.Thm_selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
import Theorems.hex_75.hex_8d.Thm_genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
import Theorems.hex_96.hex_62.Thm_actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
import Theorems.hex_24.hex_95.Thm_admissibleClockGeometryGivesExactRecordInputsV1
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false
open scoped NNReal
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05 Kyprianou.Ch07
open scoped NNReal ENNReal Topology Classical

theorem sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    [IsProbabilityMeasure P] [P.IsComplete] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hZ : IsBivariateSubordinator Q Z) (hZ0 : ∀ w, Z 0 w = (0,0))
    (hE0 : Q {w | (0:WithTop NNReal) < E w} = 1)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (At As : Set NNReal) (hT : MeasurableSet ((fun z : NNReal => (z:ℝ)) '' At))
    (hS : MeasurableSet ((fun z : NNReal => (z:ℝ)) '' As)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let AP (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let BP (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
      else (⊤,⊤)
    let A (w : Ω) := (D w, AP w)
    let B (w : Γ) := (E w, BP w)
    let f (s : NNReal) (w : Γ) : ℝ := (Z s w).1
    let g (s : NNReal) (w : Γ) : ℝ := (Z s w).2
    let fl (s : NNReal) (w : Γ) := Function.leftLim (fun r => f r w) s
    let gl (s : NNReal) (w : Γ) := Function.leftLim (fun r => g r w) s
    let T := (fun z : NNReal => (z:ℝ)) '' At
    let S := (fun z : NNReal => (z:ℝ)) '' As
    Measurable A → Measurable B → Measure.map A P = Measure.map B Q →
    P {w | let t := passageFiniteTime X (fun _ => ⊤) x w
      let a := lastMaximumContactBeforeUpcrossing X x w
      PassageFinite X (fun _ => ⊤) x w ∧ y < X t w-x ∧ t-a ∈ At ∧ a ∈ As} =
    Q {w | let t := passageFiniteTime g E x w
      PassageFinite g E x w ∧ f t w-fl t w ∈ T ∧ fl t w ∈ S ∧
      x-gl t w ∈ Icc 0 x ∧ y < g t w-x} := by sorry
