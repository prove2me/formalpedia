-- Prove2me | Theorems.hex_6d.hex_79.Thm_Erdos307_kill_jacobi
-- name    : Erdos307.kill_jacobi
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:14.570089+00:00
-- url     : https://prove2.me/theorems/6d79505f-7567-50e2-af0b-97b17c58ef00
-- title:
--   Jacobi-symbol version
-- statement:
--   Jacobi-symbol version: no factorisation of `d` is needed.
--
--   _Role:_ part of the known reductions for Erdős Problem 307 (erdosproblems.com/307, open): finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Sixty.lean#L45-L52

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.kill_jacobi {d : ℕ} {α M' : ℤ} (hdvd : (d : ℤ) ∣ α) (hJ : jacobiSym M' d = -1)
    (r : ℤ) : ¬ IsSquare (r * α + M') := by sorry
