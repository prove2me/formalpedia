-- Prove2me | Theorems.hex_93.hex_bd.Thm_markedClockEncodedDeterministicLaw
-- name    : markedClockEncodedDeterministicLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:49:46.63253+00:00
-- url     : https://prove2.me/theorems/93bde74b-0d45-5ed3-a256-0b9d2bf8ff60
-- title:
--   markedClockEncodedDeterministicLaw
-- statement:
--   Automatically extracted helper theorem markedClockEncodedDeterministicLaw from oversized parent candidate 6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1.
-- source:
--   candidate-decomposition:7062075b-9f31-59c7-9516-bd2e1c491854:6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem markedClockEncodedDeterministicLaw
    {Omega Z : Type} [MeasurableSpace Omega] [MeasurableSpace Z]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    (pi : Z → Omega) (hpi : Measurable pi) (hmap : Measure.map pi Q = P)
    (X : NNReal → Omega → ℝ) (hX : ∀ t, Measurable (X t))
    (marks : Nat → Z → NNReal) (hm : ∀ i, Measurable (marks i))
    (N : NNReal → Z → Nat) (hN : ∀ t, Measurable (N t))
    (lam : ℝ)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : ℝ))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (G : NNReal → MeasurableSpace Z) (hG : ∀ t, G t ≤ (inferInstance : MeasurableSpace Z))
    (hJoint :
      ∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set ℝ)
        (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set Z),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Z (G t) B →
      Q {z | z ∈ B ∧ N t z = j ∧ (∀ i, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ N t z = j} * P {w | ∀ i, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i})) :
    let Y : NNReal → Z → (Sum NNReal Nat → ℝ) := fun t z =>
      Sum.elim (fun u => X (t+u) (pi z) - X t (pi z)) (fun i => ((marks (N t z + 1+i) z : NNReal) : ℝ))
    let Y₀ : Z → (Sum NNReal Nat → ℝ) := fun z =>
      Sum.elim (fun u => X u (pi z)) (fun i => ((marks (1+i) z : NNReal) : ℝ))
    (∀ s, Measurable (Y s)) ∧ Measurable Y₀ ∧
    ∀ s B, @MeasurableSet Z (G s) B →
      Measure.map (Y s) (Q.restrict B) = Q B • Measure.map Y₀ Q := by sorry
