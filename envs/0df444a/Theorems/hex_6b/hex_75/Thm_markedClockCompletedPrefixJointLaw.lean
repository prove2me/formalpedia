-- Prove2me | Theorems.hex_6b.hex_75.Thm_markedClockCompletedPrefixJointLaw
-- name    : markedClockCompletedPrefixJointLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:22:25.949188+00:00
-- url     : https://prove2.me/theorems/6b75c545-c048-5c8d-a761-e3143a481067
-- title:
--   markedClockCompletedPrefixJointLaw
-- statement:
--   Automatically extracted helper theorem markedClockCompletedPrefixJointLaw from oversized parent candidate 89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0.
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

open Kyprianou.Ch06
theorem markedClockCompletedPrefixJointLaw
    {Omega : Type} [MeasurableSpace Omega]
    {OmegaExt : Type} [mAmb : MeasurableSpace OmegaExt]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure OmegaExt) [IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega)
    (hpi_map : Measure.map pi Q = P)
    (F : NNReal → MeasurableSpace Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (lam : Real)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi)
    (hFle : ∀ t : NNReal, F t ≤ (inferInstance : MeasurableSpace Omega))
    (u : NNReal) (j k : Nat)
    (A : Fin k → Set NNReal) (hA : ∀ i, MeasurableSet (A i))
    (U : Set Omega) (hU : MeasurableSet U) (p : ENNReal) (hp : p ≠ ⊤)
    (hind : ∀ B, @MeasurableSet Omega (F u) B → P (B ∩ U) = P B * p)
    (Hc : MeasurableSpace OmegaExt)
    (hHc_def : Hc = (MeasurableSpace.comap pi (F u) ⊔
      ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}) :
    ∀ B' : Set OmegaExt, @MeasurableSet OmegaExt Hc B' →
      Q {z : OmegaExt | z ∈ B' ∧ (pi z ∈ U ∧ (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i))} =
        Q B' * (p * ∏ i : Fin k, Q {z : OmegaExt | marks (i : Nat) z ∈ A i}) := by sorry
