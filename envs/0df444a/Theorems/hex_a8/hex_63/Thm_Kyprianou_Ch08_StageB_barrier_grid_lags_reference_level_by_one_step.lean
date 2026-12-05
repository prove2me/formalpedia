-- Prove2me | Theorems.hex_a8.hex_63.Thm_Kyprianou_Ch08_StageB_barrier_grid_lags_reference_level_by_one_step
-- name    : Kyprianou.Ch08.StageB.barrier_grid_lags_reference_level_by_one_step
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:40:09.910846+00:00
-- url     : https://prove2.me/theorems/a863591f-61e6-5c03-8eb8-eef03b201157
-- title:
--   Barrier dividend grid lags the continuous record by at most one step
-- statement:
--   Admit every grid level strictly below a nonnegative record and no level above it, with zero always admitted. The supremum of admitted grid levels lies within one grid step below the record. Refining the grid by an integer factor never decreases the supremum. The inclusion of an equal boundary level is intentionally optional.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set

theorem Kyprianou.Ch08.StageB.barrier_grid_lags_reference_level_by_one_step (C : ℝ → Prop) (u d : ℝ) (hu : 0 ≤ u) (hd : 0 < d)
    (hL : ∀ v, 0 ≤ v → v < u → C v) (hU : ∀ v, C v → v ≤ u) :
    let S := fun e : ℝ => sSup {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * e ∧ (n = 0 ∨ C v)}
    0 ≤ S d ∧ S d ≤ u ∧ u - d ≤ S d ∧ ∀ k : ℕ, 0 < k → S ((k : ℝ) * d) ≤ S d := by sorry
