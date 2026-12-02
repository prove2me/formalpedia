-- Prove2me | Theorems.hex_a4.hex_87.Thm_PrimeEndings_candidate_prime_above
-- name    : PrimeEndings.candidate_prime_above
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:14:30.005439+00:00
-- url     : https://prove2.me/theorems/a487c3aa-9bfb-5a08-968b-18ffe417a26d
-- title:
--   A prime ending in 1, 3, 7 or 9 above every bound
-- statement:
--   For every $n$ there is a prime $p>n$ with $p\bmod10\in\{1,3,7,9\}$ (the least prime factor of $10\,(n+5)!+1$).
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `candidate_prime_above`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem candidate_prime_above (n : ℕ) :
    ∃ p, p.Prime ∧ n < p ∧ (p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) := by sorry
end PrimeEndings
