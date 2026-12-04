-- Prove2me | Theorems.hex_c5.hex_21.Thm_actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
-- name    : actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:06:56.144625+00:00
-- url     : https://prove2.me/theorems/c5215d78-3ff0-55f8-9bfe-a2092a299428
-- title:
--   The actual admissible ascending ladder has an exact independent-lifetime stopped model
-- statement:
--   For an arbitrary admissible maximum clock, its actual total local time and whole raw stopped bivariate ladder path are measurable on the completion and have exactly the joint law of a genuine bivariate subordinator killed at an independent exponential lifetime, allowing infinite lifetime at rate zero.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_e7.hex_75.Thm_actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
import Theorems.hex_f4.hex_4a.Thm_actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_6d.hex_14.Thm_totalMonotoneClockMeasurableOnCompleteSampleV1
import Theorems.hex_ea.hex_69.Thm_noKillingLadderHasOriginNormalizedIndependentModelV1
import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
    {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let Ω := NullMeasurableSpace Omega P
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) :=
      ((inverseLocalTime L t w).untopD 0,
        (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) :=
      if (t:WithTop NNReal) < D w then
        (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)
    Measurable D ∧ Measurable A ∧
      ∃ (Γ : Type) (mΓ : MeasurableSpace Γ),
        letI : MeasurableSpace Γ := mΓ
        ∃ (Q : Measure Γ) (Z : NNReal → Γ → NNReal × NNReal)
            (E : Γ → WithTop NNReal) (η : ℝ),
          IsProbabilityMeasure Q ∧ IsBivariateSubordinator Q Z ∧
          (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧ 0 ≤ η ∧
          (η = 0 → ∀ w, E w = ⊤) ∧ IndepFun E (fun w t => Z t w) Q ∧
          (∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
            ENNReal.ofReal (Real.exp (-η*(t:ℝ)))) ∧
          Measure.map (fun w => (D w,A w)) P.completion =
            Measure.map (fun w => (E w,fun t : NNReal =>
              if (t:WithTop NNReal) < E w then
                (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
              else (⊤,⊤))) Q := by sorry
