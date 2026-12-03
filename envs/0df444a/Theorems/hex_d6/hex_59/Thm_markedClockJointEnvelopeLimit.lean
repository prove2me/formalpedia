-- Prove2me | Theorems.hex_d6.hex_59.Thm_markedClockJointEnvelopeLimit
-- name    : markedClockJointEnvelopeLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:22:24.692699+00:00
-- url     : https://prove2.me/theorems/d659217c-1083-5159-9740-3357cd8699fc
-- title:
--   markedClockJointEnvelopeLimit
-- statement:
--   Automatically extracted helper theorem markedClockJointEnvelopeLimit from oversized parent candidate 89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0.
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
theorem markedClockJointEnvelopeLimit
    {Z Ω : Type} [MeasurableSpace Z] [MeasurableSpace Ω]
    (Q : Measure Z) [IsProbabilityMeasure Q] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : Nat) (Y : Ω → (Fin k → ℝ)) (hY : Measurable Y)
    (f : Nat → Z → (Fin k → ℝ)) (f₀ : Z → (Fin k → ℝ))
    (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
    (hconv : ∀ᵐ z ∂Q, Tendsto (fun n => f n z) atTop (nhds (f₀ z)))
    (T : Nat → Set Z) (T₀ W : Set Z)
    (hT : ∀ n, MeasurableSet (T n)) (hT₀ : MeasurableSet T₀) (hW : MeasurableSet W)
    (hstable : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ T n ↔ z ∈ T₀)
    (c : ENNReal) (hc : c ≠ ⊤)
    (hdet : ∀ (n : Nat) (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Q {z | z ∈ T n ∧ (∀ i, f n z i ∈ A i) ∧ z ∈ W} =
        Q (T n) * P {w | ∀ i, Y w i ∈ A i} * c) :
    ∀ (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Q {z | z ∈ T₀ ∧ (∀ i, f₀ z i ∈ A i) ∧ z ∈ W} =
        Q T₀ * P {w | ∀ i, Y w i ∈ A i} * c := by sorry
