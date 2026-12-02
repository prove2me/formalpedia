-- Prove2me | Theorems.hex_87.hex_08.Thm_PrimeEndings_next_pickup_prime
-- name    : PrimeEndings.next_pickup_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:16:44.556074+00:00
-- url     : https://prove2.me/theorems/8708cbcd-eecf-5b2e-88e5-a55488383ab1
-- title:
--   The next number standing is the next prime
-- statement:
--   If $3\le P<n$, $n$ is still standing after the primes up to $P$, and nothing between $P$ and $n$ is, then $n$ is prime and the only prime strictly between $P$ and $n$ is possibly $5$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `next_pickup_prime`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem next_pickup_prime (P n : ℕ) (hP : 3 ≤ P) (hPn : P < n) (ha : Alive P n)
    (hmin : ∀ m, P < m → m < n → ¬ Alive P m) :
    n.Prime ∧ ∀ q, q.Prime → P < q → q < n → q = 5 := by sorry
end PrimeEndings
