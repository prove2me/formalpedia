-- Prove2me | Theorems.hex_5a.hex_4e.Thm_strictNewMaximumRecordHasLaterContactsImmediatelyV1
-- name    : strictNewMaximumRecordHasLaterContactsImmediatelyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:56:46.155358+00:00
-- url     : https://prove2.me/theorems/5a4edb7b-5c3b-57d8-8979-f7bc71e3e338
-- title:
--   Positive strict records for regular Lévy paths have maximum contacts immediately to their right
-- statement:
--   On a right-continuous locally bounded real path with the nonnegative post-passage germ at every rational level, any strict new running-maximum record is followed by another genuine maximum contact in every right neighbourhood.
-- source:
--   Pathwise geometry supporting Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_7e.hex_d1.Thm_intermediateLevelFirstStrictPassageIsMaximumContactV1
import Theorems.hex_f6.hex_0d.Thm_Kyprianou_Ch05_unkilledStrictUpcrossing_eq_firstHittingTime
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem strictNewMaximumRecordHasLaterContactsImmediatelyV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hG : ∀ c : ℚ,
      let τ := Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w
      τ ≠ ⊤ → ∀ d : ℚ, 0 < d →
        ∃ q : ℚ, 0 < q ∧ q < d ∧
          X (τ.untopD 0 + (q:ℝ).toNNReal) w ≥ X (τ.untopD 0) w) :
    ∀ t : NNReal, 0 < t → ∀ b : ℝ,
      (∀ a < t, runningMaximum X a w ≤ b) → b < runningMaximum X t w →
      ∀ u > t, ∃ v : NNReal, t < v ∧ v < u ∧ X v w = runningMaximum X v w := by
  sorry
