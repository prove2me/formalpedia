-- Prove2me | Theorems.hex_b6.hex_3f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseOccupationSlope
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:10:09.865224+00:00
-- url     : https://prove2.me/theorems/b63f860f-d6bc-4c93-b04e-667ab6cf942b
-- title:
--   Continuous maximum local time inverse has its occupation slope at zero
-- statement:
--   The continuous admissible maximum clock has inverse small-time slope equal to its deterministic occupation coefficient.
-- source:
--   Kyprianou (2006), Corollary 6.11, continuous clock case.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlope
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
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))
    (hSurv : ∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤) :
    ∀ᵐ omega ∂P, Tendsto (fun t : NNReal =>
      (inverseLocalTime L t omega).untopD 0 / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  sorry
