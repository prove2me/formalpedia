-- Prove2me | Theorems.hex_6f.hex_ef.Thm_Kyprianou_Ch06_WorkerC_ladderTimeExponentExists
-- name    : Kyprianou.Ch06.WorkerC.ladderTimeExponentExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:01:13.371131+00:00
-- url     : https://prove2.me/theorems/6fefd2b0-4c45-523d-b3e1-568acbe75ed7
-- title:
--   Existence of killed ladder-time Laplace exponent with a nonnegative drift
-- statement:
--   The ascending inverse local time has a killed-subordinator Laplace exponent for some nonnegative drift, killing rate and Lévy measure.
-- source:
--   Kyprianou (2006), Corollary 6.11

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.ladderTimeExponentExists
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
    let isTimeExponent := fun (kill d : NNReal) (nu : Measure NNReal) =>
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L s omega
          if tau = ⊤ then (0 : Real) else
            Real.exp (-(q : Real) * (↑(tau.untopD 0) : Real)) ∂P) =
          Real.exp (-(s : Real) * ((kill : Real) +
            (d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
    (∃ (kill d : NNReal) (nu : Measure NNReal), isTimeExponent kill d nu) := by
  sorry
