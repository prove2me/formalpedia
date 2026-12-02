-- Prove2me | Theorems.hex_99.hex_da.Thm_Kyprianou_Ch06_WorkerC_deterministicContactShortGapBoundV1
-- name    : Kyprianou.Ch06.WorkerC.deterministicContactShortGapBoundV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T05:18:13.63382+00:00
-- url     : https://prove2.me/theorems/99da425c-4394-5674-8e64-19958077d287
-- title:
--   Deterministic short-gap bound from envelope and threshold
-- statement:
--   Irregularity yields uniform deterministic short-gap bound: next strict contact after any deterministic time falls within d with probability at most p<1 conditional on any past event.
-- source:
--   Kyprianou Ch06 irregular branch: deterministic gap implies restarted envelope bound via maximumRestartAtContact; envelope (6f91) plus threshold (cdfd) plus finite-dimensional independence extended by Dynkin gives uniform p<1.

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

theorem Kyprianou.Ch06.WorkerC.deterministicContactShortGapBoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ ∀ (s : NNReal) (B : Set Omega), @MeasurableSet Omega (F s) B → P {w | w ∈ B ∧ sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | s < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}) ≠ ⊤ ∧ sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | s < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}) ≤ (s : WithTop NNReal) + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B} := by
  sorry
