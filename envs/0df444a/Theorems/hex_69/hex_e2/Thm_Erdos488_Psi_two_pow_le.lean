-- Prove2me | Theorems.hex_69.hex_e2.Thm_Erdos488_Psi_two_pow_le
-- name    : Erdos488.Psi_two_pow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:39.388174+00:00
-- url     : https://prove2.me/theorems/69e21d27-adc3-510d-bcad-5b7e25fbe05f
-- title:
--   Upper bound
-- statement:
--   Upper bound: a smooth number up to `2^L` is determined by its exponents at the primes below 62, each of which is at most `L`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Smooth.lean#L69-L103

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth

open Finset Filter Topology
open scoped Classical
open Erdos488

theorem Erdos488.Psi_two_pow_le (L : ℕ) : Psi (2 ^ L) ≤ (L + 1) ^ (Nat.primesBelow 62).card := by sorry
