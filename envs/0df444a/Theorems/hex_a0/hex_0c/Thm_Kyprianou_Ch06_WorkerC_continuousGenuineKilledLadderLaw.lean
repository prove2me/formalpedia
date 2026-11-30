-- Prove2me | Theorems.hex_a0.hex_0c.Thm_Kyprianou_Ch06_WorkerC_continuousGenuineKilledLadderLaw
-- name    : Kyprianou.Ch06.WorkerC.continuousGenuineKilledLadderLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:01:06.210436+00:00
-- url     : https://prove2.me/theorems/a00c1b2a-760e-5f5f-a478-f36253aeb592
-- title:
--   Continuous local time finite-lifetime ladder law on genuine path space
-- statement:
--   For a continuous admissible maximum clock with almost surely finite total local time, the actual killed inverse ladder process and lifetime have the joint law of a genuine monotone cadlag bivariate subordinator killed at an independent exponentially distributed time.
-- source:
--   Kyprianou (2006), Theorem 6.10, continuous-clock finite-lifetime case

import Theorems.hex_1d.hex_d9.Thm_Kyprianou_Ch06_WorkerC_genuineKilledLawFromRegeneration
import Theorems.hex_a3.hex_6b.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderStoppedInterface
import Theorems.hex_1c.hex_e5.Thm_Kyprianou_Ch06_WorkerC_continuousFiniteLifetimeRate
import Theorems.hex_01.hex_28.Thm_Kyprianou_Ch06_WorkerC_ladderObservablesMeasurable
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology symmDiff
set_option autoImplicit false


open Kyprianou.Ch06

/-- The corrected finite-lifetime ladder law for an actual continuous local clock. -/

theorem Kyprianou.Ch06.WorkerC.continuousGenuineKilledLadderLaw
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hf : ∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ≠ ⊤) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    ∃ q : Real, 0 < q ∧
        (∀ t : NNReal,
          P {omega | (t : WithTop NNReal) < totalLocalTime omega} =
            ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
        ∃ Q : Measure (Path × NNReal),
          IsProbabilityMeasure Q ∧
          IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
          (∀ t : NNReal,
            Q {z | t < z.2} =
              ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (NNReal × NNReal)) (B : Set NNReal),
            (∀ i, MeasurableSet (A i)) → MeasurableSet B →
            Q {z | z.2 ∈ B ∧
              (∀ i : Fin k, z.1.1 (times i) ∈ A i)} =
              Q {z | z.2 ∈ B} *
              Q {z | ∀ i : Fin k, z.1.1 (times i) ∈ A i}) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k, killed omega (times i) ∈ A i} =
            Q {z | ∀ i : Fin k,
              (if times i < z.2 then
                (((z.1.1 (times i)).1 : WithTop NNReal),
                 ((z.1.1 (times i)).2 : WithTop NNReal))
               else (⊤, ⊤)) ∈ A i}) ∧
          Measure.map (fun omega => (totalLocalTime omega, killed omega)) P =
            Measure.map (fun z : Path × NNReal =>
              ((z.2 : WithTop NNReal), fun t : NNReal =>
                if t < z.2 then
                  (((z.1.1 t).1 : WithTop NNReal), ((z.1.1 t).2 : WithTop NNReal))
                else (⊤, ⊤))) Q := by
  sorry
