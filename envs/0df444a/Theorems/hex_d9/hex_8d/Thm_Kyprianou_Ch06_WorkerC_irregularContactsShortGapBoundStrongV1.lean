-- Prove2me | Theorems.hex_d9.hex_8d.Thm_Kyprianou_Ch06_WorkerC_irregularContactsShortGapBoundStrongV1
-- name    : Kyprianou.Ch06.WorkerC.irregularContactsShortGapBoundStrongV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T06:44:19.681402+00:00
-- url     : https://prove2.me/theorems/d98d5906-165b-56b4-845c-22125446d345
-- title:
--   Strong short-gap bound for a given stopping contact recursion
-- statement:
--   Given a stopping strict-contact recursion $T$, there are $d>0$, $p<1$ with the strong $F_t$-truncation short-gap bound. Second split of $74ebf$; combines with stopping-only to close the parent. Uses $6f91+cdfd$ envelope, deterministic shift law, countable discretisation and limit.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; bound-only split of 74ebf29f. T from stopping-only; envelope H lower bounds gaps; strong Markov via deterministic grids.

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

theorem Kyprianou.Ch06.WorkerC.irregularContactsShortGapBoundStrongV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (T : Nat → Omega → WithTop NNReal)
    (hT0 : ∀ w : Omega, T 0 w = 0)
    (hTsucc : ∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}))
    (hMono : ∀ w : Omega, Monotone (fun n => T n w))
    (hStop : ∀ n : Nat, IsStopTime F (T n)) :
    ∃ (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ (∀ (n : Nat) (B : Set Omega), (∀ (t : NNReal), @MeasurableSet Omega (F t) (B ∩ {w | T n w ≤ (t : WithTop NNReal)})) → P {w | w ∈ B ∧ T (n + 1) w ≠ ⊤ ∧ T (n + 1) w ≤ T n w + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B ∧ T n w ≠ ⊤}) := by sorry
