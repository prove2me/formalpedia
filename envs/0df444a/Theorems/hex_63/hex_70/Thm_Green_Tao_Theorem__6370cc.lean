-- Prove2me | Theorems.hex_63.hex_70.Thm_Green_Tao_Theorem__6370cc
-- name    : Green_Tao_Theorem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-06-25T18:46:16.770453+00:00
-- url     : https://prove2.me/theorems/6370cc7f-c370-46d0-885a-9620c4380b76
-- statement:
--   **Green–Tao theorem.** The primes contain arbitrarily long arithmetic progressions: for every $N$ there is a set of primes that forms an arithmetic progression of cardinality at least $N$. (Proved by Green and Tao, 2004; statement following the DeepMind formal-conjectures library, Erdős problem 219.)
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/219.lean

import Mathlib

def IsAPOfLengthWithDM (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < l)}

def IsAPOfLengthDM (s : Set ℕ) (l : ℕ∞) : Prop := ∃ a d : ℕ, IsAPOfLengthWithDM s l a d

def primeArithmeticProgressionsDM : Set (Set ℕ) :=
  {s | (∀ p ∈ s, p.Prime) ∧ ∃ l > (0 : ℕ∞), IsAPOfLengthDM s l}

theorem Green_Tao_Theorem :
    ∀ N : ℕ, ∃ s ∈ primeArithmeticProgressionsDM, (N : ℕ∞) ≤ ENat.card s := by sorry
