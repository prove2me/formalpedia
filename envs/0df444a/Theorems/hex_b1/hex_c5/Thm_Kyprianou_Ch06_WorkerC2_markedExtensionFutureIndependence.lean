-- Prove2me | Theorems.hex_b1.hex_c5.Thm_Kyprianou_Ch06_WorkerC2_markedExtensionFutureIndependence
-- name    : Kyprianou.Ch06.WorkerC2.markedExtensionFutureIndependence
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T03:54:10.155206+00:00
-- url     : https://prove2.me/theorems/b1c52b5a-85ac-5d45-a567-74d0078420df
-- title:
--   Future increments stay independent in marked extension
-- statement:
--   In the marked extension, future Levy increments stay independent of the count-stratified filtration: stratification plus base independence lifts the original independent-past property through the projection.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 decomposition: isolate future independence for f9e parent.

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

theorem Kyprianou.Ch06.WorkerC2.markedExtensionFutureIndependence {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt] (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure OmegaExt) [IsProbabilityMeasure Q] (pi : OmegaExt → Omega) (hpi_map : Measure.map pi Q = P) (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega) (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) (marks : Nat → OmegaExt → NNReal) (Fext : NNReal → MeasurableSpace OmegaExt) (N : NNReal → OmegaExt → Nat) (H : NNReal → Nat → MeasurableSpace OmegaExt) (hHstrat : ∀ t B, @MeasurableSet OmegaExt (Fext t) B → ∀ j, @MeasurableSet OmegaExt (H t j) (B ∩ {w | N t w = j})) (hBase : ∀ t, MeasurableSpace.comap pi (F t) ≤ H t 0) (hMarkIndep : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) : (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) := by sorry
