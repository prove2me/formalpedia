-- Prove2me | Theorems.hex_aa.hex_35.Thm_Erdos307_structure_thm
-- name    : Erdos307.structure_thm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:14.942458+00:00
-- url     : https://prove2.me/theorems/aa359153-e706-5d9d-9ca5-f65dc57901e6
-- title:
--   Structure theorem
-- statement:
--   **Structure theorem.** If `P` and `Q` are sets of pairwise coprime positive integers with `(∑_P 1/p)(∑_Q 1/q) = 1`, then `num P = ∏ Q`, `num Q = ∏ P` and `∏ P`, `∏ Q` are coprime.
--
--   _Role:_ part of the known reductions for Erdős Problem 307 (erdosproblems.com/307, open): finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Basic.lean#L71-L115

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.structure_thm {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    num P = ∏ t ∈ Q, t ∧ num Q = ∏ t ∈ P, t ∧ Nat.Coprime (∏ t ∈ P, t) (∏ t ∈ Q, t) := by sorry
