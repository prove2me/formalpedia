-- Prove2me | Theorems.hex_b2.hex_a1.Thm_Erdos488_mem_window_of_dvd
-- name    : Erdos488.mem_window_of_dvd
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:56.035025+00:00
-- url     : https://prove2.me/theorems/b2a17fd4-e550-52aa-a94b-8db65d3257ca
-- title:
--   Step 1
-- statement:
--   **Step 1.** A multiple `k ≤ 67T - 1` of a smooth `a > T` is itself smooth and above `T`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Counting.lean#L136-L147

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488

theorem Erdos488.mem_window_of_dvd {T a k : ℕ} (ha : a ∈ S) (hTa : T < a) (hk : 1 ≤ k)
    (hkn : k ≤ 67 * T - 1) (hak : a ∣ k) : k ∈ S ∧ T < k := by sorry
