-- Prove2me | Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
-- name    : positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:35.092166+00:00
-- url     : https://prove2.me/theorems/572abe4a-c4c6-55f0-b956-0c0c3f109640
-- title:
--   Finite hitting-time infima contact closed targets
-- statement:
--   For a right-continuous path, a finite infimum of strictly-positive contact times with a closed target still lands in that target at the infimum, and each positive contact is no earlier than the infimum.
-- source:
--   Kyprianou (2006), Chapters 3 and 7, proof of point hitting and the resolvent test.

import Mathlib
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
    (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    (∀ t : NNReal, 0 < t → X t w ∈ B →
      Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
    (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by sorry
