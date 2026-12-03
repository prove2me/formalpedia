-- Prove2me | Theorems.hex_98.hex_c2.Thm_markedClockCountableRunningMaximum
-- name    : markedClockCountableRunningMaximum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:49:47.137004+00:00
-- url     : https://prove2.me/theorems/98c25260-516c-5ad8-8679-0299f25e597c
-- title:
--   markedClockCountableRunningMaximum
-- statement:
--   Automatically extracted helper theorem markedClockCountableRunningMaximum from oversized parent candidate 6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1.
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

theorem markedClockCountableRunningMaximum
    (D : Set NNReal) (E : (D → ℝ) × NNReal → ℝ) (hE : Measurable E)
    (hEval : ∀ x : NNReal → ℝ, (∀ t, ContinuousWithinAt x (Set.Ici t) t) → ∀ t,
      E ((fun d : D => x d), t) = x t)
    (d : Nat → NNReal) (hD : DenseRange d) (h0 : d 0 = 0) :
    ∃ M : (D → ℝ) × NNReal → ℝ, Measurable M ∧
    ∀ x : NNReal → ℝ, (∀ t, ContinuousWithinAt x (Set.Ici t) t) →
      ∀ t, BddAbove (x '' Set.Icc 0 t) →
      M ((fun a : D => x a),t) = sSup (x '' Set.Icc 0 t) := by sorry
