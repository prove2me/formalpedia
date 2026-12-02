-- Prove2me | Theorems.hex_4a.hex_61.Thm_Kyprianou_Ch06_WorkerC_irregularContactsShortGapBoundV1
-- name    : Kyprianou.Ch06.WorkerC.irregularContactsShortGapBoundV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T05:11:43.967409+00:00
-- url     : https://prove2.me/theorems/4a61e756-5259-588f-b3a0-cbd3e7d1d2c7
-- title:
--   Conditional short-gap bound for irregular maximum-contact recursion
-- statement:
--   Irregularity yields a positive delay threshold and a monotone stopping contact recursion whose conditional short-gap probability is uniformly bounded by a constant p<1.
-- source:
--   Kyprianou (2006), Theorem 6.7 irregular branch: envelope (6f91) plus delay threshold (cdfd) plus delayed-contact stops (0913) plus strict step (1a65) give monotone stopping recursion with uniform conditional short-gap bound; parent 1cbfd234 then applies nonexplosion (357c) and divergent cover (9570).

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

theorem Kyprianou.Ch06.WorkerC.irregularContactsShortGapBoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (T : Nat → Omega → WithTop NNReal) (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) ∧ (∀ (n : Nat) (B : Set Omega), @MeasurableSet Omega (InformationAtStop F (T n)) B → P {w | w ∈ B ∧ T (n + 1) w ≠ ⊤ ∧ T (n + 1) w ≤ T n w + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B ∧ T n w ≠ ⊤}) := by
  sorry
