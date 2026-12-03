-- Prove2me | Theorems.hex_b0.hex_a8.Thm_markedClockStoppedJointLawFromDeterministic
-- name    : markedClockStoppedJointLawFromDeterministic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:49:46.529225+00:00
-- url     : https://prove2.me/theorems/b0a8ae25-4a48-51b5-b9fd-51e99644f47b
-- title:
--   markedClockStoppedJointLawFromDeterministic
-- statement:
--   Automatically extracted helper theorem markedClockStoppedJointLawFromDeterministic from oversized parent candidate 6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1.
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

theorem markedClockStoppedJointLawFromDeterministic
    {Omega I : Type} [MeasurableSpace Omega]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → (I → ℝ)) (hY : ∀ s, Measurable (Y s))
    (hRight : ∀ᵐ w ∂Q, ∀ (s : NNReal) (i : I),
      ContinuousWithinAt (fun t => Y t w i) (Set.Ici s) s)
    (ν : Measure (I → ℝ))
    (hDet : ∀ (s : NNReal) (B : Set Omega), MeasurableSet[F s] B →
      Measure.map (Y s) (Q.restrict B) = Q B • ν)
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ w, tau w ≠ ⊤ → tau w = (finiteTime w : WithTop NNReal)) :
    AEMeasurable (fun w => Y (finiteTime w) w) (Q.restrict {w | tau w ≠ ⊤}) ∧
    ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {w : Omega | tau w ≤ (s : WithTop NNReal)})) →
      Measure.map (fun w => Y (finiteTime w) w)
        (Q.restrict (B ∩ {w : Omega | tau w ≠ ⊤})) =
      Q (B ∩ {w : Omega | tau w ≠ ⊤}) • ν := by sorry
