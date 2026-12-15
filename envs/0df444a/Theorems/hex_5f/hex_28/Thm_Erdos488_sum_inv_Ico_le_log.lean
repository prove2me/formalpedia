-- Prove2me | Theorems.hex_5f.hex_28.Thm_Erdos488_sum_inv_Ico_le_log
-- name    : Erdos488.sum_inv_Ico_le_log
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:08.115173+00:00
-- url     : https://prove2.me/theorems/5f283b30-16c5-5257-b5aa-5dc3315ab4dc
-- title:
--   Telescoping
-- statement:
--   Telescoping: `Σ_{a ≤ T < b} 1/T ≤ log (b - 1) - log (a - 1)` for `2 ≤ a ≤ b`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Analytic.lean#L30-L46

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.sum_inv_Ico_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ T ∈ Ico a b, (1 / (T : ℝ)) ≤ log ((b : ℝ) - 1) - log ((a : ℝ) - 1) := by sorry
