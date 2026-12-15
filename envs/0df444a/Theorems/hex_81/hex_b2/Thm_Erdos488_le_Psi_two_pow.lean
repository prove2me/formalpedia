-- Prove2me | Theorems.hex_81.hex_b2.Thm_Erdos488_le_Psi_two_pow
-- name    : Erdos488.le_Psi_two_pow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:50.349418+00:00
-- url     : https://prove2.me/theorems/81b2e5b0-e896-51ca-a012-692d69b47de8
-- title:
--   Lower bound from the powers of two
-- statement:
--   Lower bound from the powers of two.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Smooth.lean#L56-L67

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth

open Finset Filter Topology
open scoped Classical
open Erdos488

theorem Erdos488.le_Psi_two_pow (L : ℕ) : L + 1 ≤ Psi (2 ^ L) := by sorry
