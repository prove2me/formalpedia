-- Prove2me | Theorems.hex_73.hex_d8.Thm_Erdos307_kill_prime
-- name    : Erdos307.kill_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:14.361367+00:00
-- url     : https://prove2.me/theorems/73d800ae-1bdd-5bab-b8c6-9b5710242c04
-- title:
--   If a prime ℓ divides α and M' is not a square mod ℓ, then r α + M' is never a square
-- statement:
--   If a prime `ℓ` divides `α` and `M'` is not a square mod `ℓ`, then `r α + M'` is never a square.
--
--   _Role:_ part of the known reductions for Erdős Problem 307 (erdosproblems.com/307, open): finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Sixty.lean#L32-L43

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.kill_prime {ℓ : ℕ} [Fact ℓ.Prime] {α M' : ℤ} (hdvd : (ℓ : ℤ) ∣ α)
    (hM : ¬ IsSquare (M' : ZMod ℓ)) (r : ℤ) : ¬ IsSquare (r * α + M') := by sorry
