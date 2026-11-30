-- Prove2me | Theorems.hex_9e.hex_50.Thm_Kyprianou_Ch06_WorkerC_ladderTimeInverseStrongSlope
-- name    : Kyprianou.Ch06.WorkerC.ladderTimeInverseStrongSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:38:18.910549+00:00
-- url     : https://prove2.me/theorems/9e509ffa-4393-5ed7-bb67-a2ced59fa30e
-- title:
--   Survival near zero and almost-sure inverse-clock drift limit
-- statement:
--   Survival near zero and almost-sure inverse-clock drift limit
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.10 and Corollary 6.11

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.ladderTimeInverseStrongSlope
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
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
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) :
    (∀ᵐ omega ∂P, (∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) ∧
      Tendsto (fun t : NNReal =>
        (inverseLocalTime L t omega).untopD 0 / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds a)) := by
  sorry
