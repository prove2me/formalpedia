-- Prove2me | Theorems.hex_98.hex_e7.Thm_PrimeEndings_known_primes_reach
-- name    : PrimeEndings.known_primes_reach
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:05:15.218399+00:00
-- url     : https://prove2.me/theorems/98e7f8ae-d38b-5db0-8375-e5e462ae3f24
-- title:
--   Known primes decide every number below the next square
-- statement:
--   Let $Y\ge 0$ and $1<n<(Y+1)^2$. If no prime $p\le Y$ divides $n$, then $n$ is prime. So the primes up to $Y$ decide primality of every number below $(Y+1)^2$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `known_primes_reach`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem known_primes_reach (Y n : ℕ) (hn : 1 < n) (hY : n < (Y + 1) * (Y + 1))
    (h : ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n) : n.Prime := by sorry
end PrimeEndings
