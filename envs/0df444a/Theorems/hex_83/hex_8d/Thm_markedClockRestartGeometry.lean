-- Prove2me | Theorems.hex_83.hex_8d.Thm_markedClockRestartGeometry
-- name    : markedClockRestartGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:49:47.135104+00:00
-- url     : https://prove2.me/theorems/838d4736-d72a-5339-8043-c87a2de983f6
-- title:
--   markedClockRestartGeometry
-- statement:
--   Automatically extracted helper theorem markedClockRestartGeometry from oversized parent candidate 6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1.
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

theorem markedClockRestartGeometry
    (x : NNReal → ℝ) (r : NNReal)
    (hx : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hb : ∀ t, BddAbove (x '' Set.Icc 0 t))
    (hr : x r = sSup (x '' Set.Icc 0 r))
    (hf : ∀ t, Set.Finite {v : NNReal | 0 < v ∧ v ≤ t ∧
      x v = sSup (x '' Set.Icc 0 v)}) :
    let y : NNReal → ℝ := fun t => x (r+t) - x r
    let S : (NNReal → ℝ) → NNReal → Set NNReal :=
      fun p t => {v | 0 < v ∧ v ≤ t ∧ p v = sSup (p '' Set.Icc 0 v)}
    (∀ t, ContinuousWithinAt y (Set.Ici t) t) ∧
    (∀ t, BddAbove (y '' Set.Icc 0 t)) ∧ (∀ t, (S y t).Finite) ∧
    (∀ t, ∀ᶠ u in nhdsWithin t (Set.Ici t), (S y u).ncard = (S y t).ncard) ∧
    (∀ t, (S x (r+t)).ncard = (S x r).ncard + (S y t).ncard) ∧
    (∀ t, sSup (y '' Set.Icc 0 t) - y t =
      sSup (x '' Set.Icc 0 (r+t)) - x (r+t)) := by sorry
