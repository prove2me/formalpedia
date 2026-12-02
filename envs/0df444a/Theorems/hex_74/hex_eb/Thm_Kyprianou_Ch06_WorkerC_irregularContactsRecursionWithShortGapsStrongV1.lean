-- Prove2me | Theorems.hex_74.hex_eb.Thm_Kyprianou_Ch06_WorkerC_irregularContactsRecursionWithShortGapsStrongV1
-- name    : Kyprianou.Ch06.WorkerC.irregularContactsRecursionWithShortGapsStrongV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T06:33:23.404156+00:00
-- url     : https://prove2.me/theorems/74ebf29f-77cc-58a0-8209-bb38c98899fc
-- title:
--   Contact recursion with stopping, monotonicity and strong short-gap bound (filtration-corrected)
-- statement:
--   Filtration-corrected version of irregularContactsRecursionWithShortGapsV1: the short-gap bound quantifies over past-measurable sets via explicit $F_t$-truncations $B\cap\{T_n\le t\}\in F_t$, not the filtration-ignoring $InformationAtStop$. The $T$ recursion, monotonicity and weak stopping are unchanged. This restores the intended strong-Markov reading and removes the $B:=E$ collapse forcing $P(E)=0$; the Ch03 upper-grid plus envelope route applies.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; correction of 1361d00e-c0ac-5c32-ae94-4f026543baf6 short-gap $B$ quantifier to $F_t$-measurable truncations. Verified $F$-ignored $IsStopTime$/$InformationAtStop$ bodies and $T_0$/$B:=E$ collapse via read-only cloud #print and $T_0$ probe.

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

theorem Kyprianou.Ch06.WorkerC.irregularContactsRecursionWithShortGapsStrongV1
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
    ∃ (T : Nat → Omega → WithTop NNReal) (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ (∀ w : Omega, T 0 w = 0) ∧ (∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) ∧ (∀ (n : Nat) (B : Set Omega), (∀ (t : NNReal), @MeasurableSet Omega (F t) (B ∩ {w | T n w ≤ (t : WithTop NNReal)})) → P {w | w ∈ B ∧ T (n + 1) w ≠ ⊤ ∧ T (n + 1) w ≤ T n w + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B ∧ T n w ≠ ⊤}) := by sorry
