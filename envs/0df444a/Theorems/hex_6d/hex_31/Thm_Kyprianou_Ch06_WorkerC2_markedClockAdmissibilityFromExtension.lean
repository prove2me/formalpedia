-- Prove2me | Theorems.hex_6d.hex_31.Thm_Kyprianou_Ch06_WorkerC2_markedClockAdmissibilityFromExtension
-- name    : Kyprianou.Ch06.WorkerC2.markedClockAdmissibilityFromExtension
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T03:54:34.869313+00:00
-- url     : https://prove2.me/theorems/6d31081c-487d-5b8e-957a-1a478df30ed8
-- title:
--   Marked clock admissibility from extension clauses
-- statement:
--   The cumulative marked clock with the stratified filtration satisfies the admissible local-time axioms once filtration, right continuity, measurability, clock shape, progressive revelation and future independence hold.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 decomposition: isolate admissibility for f9e parent.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.markedClockAdmissibilityFromExtension {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt] (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure OmegaExt) [IsProbabilityMeasure Q] (pi : OmegaExt → Omega) (marks : Nat → OmegaExt → NNReal) (Fext : NNReal → MeasurableSpace OmegaExt) (n : NNReal → Omega → Nat) (L : NNReal → OmegaExt → NNReal) (X : NNReal → Omega → Real) (hFilt : IsFiltration Fext) (hRc : IsRightContinuousFiltration Fext) (hLmeas : ∀ t, @Measurable OmegaExt NNReal (Fext t) inferInstance (L t)) (hClock : ∀ᵐ z ∂Q, ∀ t : NNReal, L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) (hMask : ∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (Fext t) {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) (hFuture : ∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) : IsAdmissibleLocalTimeAtMaximum Q Fext (fun t z => X t (pi z)) L := by sorry
