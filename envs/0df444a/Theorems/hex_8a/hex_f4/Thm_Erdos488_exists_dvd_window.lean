-- Prove2me | Theorems.hex_8a.hex_f4.Thm_Erdos488_exists_dvd_window
-- name    : Erdos488.exists_dvd_window
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:56.004166+00:00
-- url     : https://prove2.me/theorems/8af4d6d3-ee37-5b8f-92fa-89dbf1151987
-- title:
--   Step 2
-- statement:
--   **Step 2.** A smooth `u > T` has a divisor in `(T, 61T]`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Counting.lean#L108-L134

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488

theorem Erdos488.exists_dvd_window {u T : ℕ} (hu : u ∈ S) (hT : 1 ≤ T) (hTu : T < u) :
    ∃ d, d ∣ u ∧ T < d ∧ d ≤ 61 * T := by sorry
