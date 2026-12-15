-- Prove2me | Theorems.hex_d8.hex_c2.Thm_Erdos488_exists_good_T
-- name    : Erdos488.exists_good_T
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:16.477433+00:00
-- url     : https://prove2.me/theorems/d8c29e00-8858-52ad-9c0f-0015bf48c8d9
-- title:
--   Step 4
-- statement:
--   **Step 4.** Some `T ≥ 1` and `Z` satisfy `2·|A_T| ≤ W·(67T - 1)·F(T, Z)`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Analytic.lean#L196-L231

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.exists_good_T : ∃ T Z : ℕ, 1 ≤ T ∧ 2 * (#(Aset T) : ℝ) ≤ W * (67 * T - 1) * F T Z := by sorry
