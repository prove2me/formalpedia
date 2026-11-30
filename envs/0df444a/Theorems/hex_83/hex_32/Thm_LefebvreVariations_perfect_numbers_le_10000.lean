-- Prove2me | Theorems.hex_83.hex_32.Thm_LefebvreVariations_perfect_numbers_le_10000
-- name    : LefebvreVariations.perfect_numbers_le_10000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:58.194933+00:00
-- url     : https://prove2.me/theorems/83329df3-4087-4f5e-9b84-a0165949b864
-- title:
--   Lefebvre's variations, No. 313 — on a theme by Euclid: the perfect numbers up to ten thousand are 6, 28, 496 and 8128
-- statement:
--   $$\{\,n\le 10^{4} : \sigma(n)=2n\,\}=\{0,6,28,496,8128\}.$$
--
--   A perfect number equals the sum of its proper divisors, $\sigma(n)=2n$. The even ones are exactly $2^{p-1}(2^{p}-1)$ with $2^{p}-1$ prime (Euclid, Euler), and whether there are infinitely many is open, as is the existence of an odd one. Up to $10^{4}$ there are four: $6,28,496,8128$.
--
--   **Formalization Note** The set is the parent's `infinitely_many_perfect_numbers` set `{n | n.divisors.sum id = 2 * n}` cut at `n ≤ 10000`. In Mathlib `Nat.divisors 0 = ∅`, so $0$ satisfies $\sigma(0)=0=2\cdot 0$ and belongs to the parent's set; it is therefore listed on the right-hand side as a junk value, not as a perfect number.
--
--   **Why this is a variation.** A variation of the open platform problem infinitely_many_perfect_numbers, in the parent's own set with the bound n <= 10^4 added: the set is exactly {0, 6, 28, 496, 8128}, where 0 is the junk value of Nat.divisors 0 = empty that the parent's set also contains. A finite check (sieve in Python) of the first four perfect numbers; no formal link to infinitude is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Euclid, Elements IX.36 (even perfect numbers from Mersenne primes) and L. Euler (converse, posthumous) (cited from memory); OEIS A000396 lists 6, 28, 496, 8128, 33550336 (cited from memory). The range n <= 10^4 was checked here by exhaustive computation in Python (a sigma sieve up to 10^5 gives only 6, 28, 496, 8128).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem perfect_numbers_le_10000 :
    {n : ℕ | n ≤ 10000 ∧ n.divisors.sum id = 2 * n} =
    (({0, 6, 28, 496, 8128} : Finset ℕ) : Set ℕ) := by
  sorry

end LefebvreVariations
