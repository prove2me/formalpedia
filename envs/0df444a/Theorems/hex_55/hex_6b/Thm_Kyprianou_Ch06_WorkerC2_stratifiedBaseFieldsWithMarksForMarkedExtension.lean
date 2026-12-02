-- Prove2me | Theorems.hex_55.hex_6b.Thm_Kyprianou_Ch06_WorkerC2_stratifiedBaseFieldsWithMarksForMarkedExtension
-- name    : Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsWithMarksForMarkedExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T03:44:30.826623+00:00
-- url     : https://prove2.me/theorems/556b2935-3954-5438-bbb6-ff21353a5903
-- title:
--   Stratified base fields with exponential marks
-- statement:
--   Product extension with exponential marks plus coarse stratified base fields: same H construction as stratifiedBaseFieldsForMarkedExtension plus the exponential law, finite-dimensional independence and base-mark independence for the same extension, so the f9e parent can use one extension for all clauses and stay under the line cap.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 decomposition: combine completeProductMarkExtension with coarse H to let f9e parent use a single extension.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_69.hex_e7.Thm_Kyprianou_Ch06_WorkerC2_completeProductMarkExtension
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsWithMarksForMarkedExtension {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F) (lambda : Real) (hl : 0 < lambda) (N : NNReal → Omega → Nat) (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (N t)) : ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt), letI : MeasurableSpace OmegaExt := mExt; ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega) (marks : Nat → OmegaExt → NNReal) (H : NNReal → Nat → MeasurableSpace OmegaExt), IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧ (∀ i, Measurable (marks i)) ∧ (∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧ (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧ (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧ (∀ j, Monotone (fun t => H t j)) ∧ (∀ t, Monotone (H t)) ∧ (∀ t j, H t j ≤ mExt) ∧ (∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A) ∧ (∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => N t (pi z))) ∧ (∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) := by sorry
