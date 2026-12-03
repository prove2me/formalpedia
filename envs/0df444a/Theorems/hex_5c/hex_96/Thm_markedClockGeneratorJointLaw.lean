-- Prove2me | Theorems.hex_5c.hex_96.Thm_markedClockGeneratorJointLaw
-- name    : markedClockGeneratorJointLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:22:24.30003+00:00
-- url     : https://prove2.me/theorems/5c962832-5dd1-5c8b-ad89-951765c83af1
-- title:
--   markedClockGeneratorJointLaw
-- statement:
--   Automatically extracted helper theorem markedClockGeneratorJointLaw from oversized parent candidate 89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0.
-- source:
--   candidate-decomposition:fff58e25-fcf8-5962-a79c-442ac80fb9a8:89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem markedClockGeneratorJointLaw
    {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (pi : Z → Ω) (marks : Nat → Z → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (hpi : Measure.map pi Q = P)
    (lam : Real)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (B U : Set Ω) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (p : ENNReal) (hind : P (B ∩ U) = P B * p)
    (j m : Nat)
    (C : Fin (j+1) → Set NNReal) (hC : ∀ i, MeasurableSet (C i))
    (A : Fin m → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    Q {z | pi z ∈ B ∧ (∀ i : Fin (j+1), marks i z ∈ C i) ∧
          pi z ∈ U ∧ (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | pi z ∈ B ∧ (∀ i : Fin (j+1), marks i z ∈ C i)} *
        p * (∏ i : Fin m, Q {z | marks i z ∈ A i}) := by sorry
