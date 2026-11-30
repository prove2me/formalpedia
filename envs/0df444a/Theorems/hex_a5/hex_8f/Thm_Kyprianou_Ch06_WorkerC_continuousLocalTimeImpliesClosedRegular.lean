-- Prove2me | Theorems.hex_a5.hex_8f.Thm_Kyprianou_Ch06_WorkerC_continuousLocalTimeImpliesClosedRegular
-- name    : Kyprianou.Ch06.WorkerC.continuousLocalTimeImpliesClosedRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:38:18.038623+00:00
-- url     : https://prove2.me/theorems/a58f3f79-647f-51cf-92be-745987cbdae9
-- title:
--   Necessity of closed positive regularity for a continuous maximum local time
-- statement:
--   Necessity of closed positive regularity for a continuous maximum local time
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.10 and Corollary 6.11

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousLocalTimeImpliesClosedRegular
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    (∃ L : NNReal → Omega → NNReal, IsContinuousLocalTimeAtMaximum P F X L) →
    IsRegularFor P X 0 (Set.Ici 0) := by
  sorry
