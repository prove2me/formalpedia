-- Prove2me | Theorems.hex_4e.hex_db.Thm_Kyprianou_Ch09_B1_sourceRunningMaximumLipschitzV1
-- name    : Kyprianou.Ch09.B1.sourceRunningMaximumLipschitzV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:31.308262+00:00
-- url     : https://prove2.me/theorems/4edb9721-8c24-5de3-ae19-4a38762d1c44
-- title:
--   Lipschitz running maximum for bounded upward speed
-- statement:
--   If increments of a path are bounded above by a nonnegative constant times elapsed time, its running maximum with an initial floor is nondecreasing and Lipschitz with that constant.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open Set
open scoped NNReal

/-- A path whose increments have upward slope at most d has a d-Lipschitz
running maximum. In particular a BV path d t−S_t with nondecreasing S has
continuous running maxima, even if X itself has jumps. -/

theorem Kyprianou.Ch09.B1.sourceRunningMaximumLipschitzV1 (X : ℝ≥0 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ s t : ℝ≥0, s ≤ t → X t ≤ X s + d * ((t : ℝ) - s)) :
    let M : ℝ≥0 → ℝ := fun t => sSup (X '' Icc 0 t)
    (∀ s t, s ≤ t → M s ≤ M t ∧ M t ≤ M s + d * ((t : ℝ) - s)) ∧
      Continuous M := by sorry
