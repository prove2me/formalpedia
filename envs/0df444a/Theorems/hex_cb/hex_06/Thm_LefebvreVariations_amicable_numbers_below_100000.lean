-- Prove2me | Theorems.hex_cb.hex_06.Thm_LefebvreVariations_amicable_numbers_below_100000
-- name    : LefebvreVariations.amicable_numbers_below_100000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:36.675255+00:00
-- url     : https://prove2.me/theorems/cb06fca9-b066-47d7-9d14-275c2c8acd5b
-- title:
--   Lefebvre's variations, No. 309 — on a theme by Euler: the amicable numbers below one hundred thousand are exactly the twenty-six members of thirteen pairs
-- statement:
--   $$\{\,n<10^{5} : \exists m\neq n,\ s(n)=m,\ s(m)=n\,\}=\{220,284,1184,1210,2620,2924,5020,5564,6232,6368,10744,10856,12285,14595,17296,18416,63020,66928,66992,67095,69615,71145,76084,79750,87633,88730\},$$
--   where $s(n)=\sigma(n)-n$ is the sum of the proper divisors of $n$.
--
--   Amicable numbers come in pairs $(n,m)$ with $s(n)=m$ and $s(m)=n$, known since antiquity ($220,284$). Whether there are infinitely many such pairs is open. The statement lists all of them below $10^{5}$: thirteen pairs, twenty-six numbers, and no partner of a member lies above $10^{5}$.
--
--   **Formalization Note** The set-builder is the parent's `infinitely_many_amicable` set with the extra bound `n < 100000`; the aliquot sum is `n.divisors.sum id - n` in `ℕ` as in the parent. For `n ≥ 1` we have `σ(n) ≥ n`, so the truncated subtraction is exact; `n = 0` has no divisors, gives `m = 0 = n` and is excluded by `m ≠ n`, and `n = 1` gives `m = 0`, whose aliquot sum `0 ≠ 1`. The right-hand side is a coerced `Finset ℕ`. The partner `m` of every member is also below $10^{5}$ (checked), so the list is closed under partners.
--
--   **Why this is a variation.** A variation of the open platform problem infinitely_many_amicable (infinitely many amicable numbers), in the parent's own set-builder with the bound n < 10^5 added: the complete list of amicable numbers in that range, 13 pairs, found by an exhaustive sieve in Python. It is the finite part of the parent that can be settled by computation. No formal link to the infinitude question is claimed.
--    Note: not yet on the platform (searched); the list was re-verified by an independent sieve and matches the known amicable pairs below 10^5.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Classical: the pair (220, 284) is traditionally attributed to the Pythagoreans; Euler (1747, cited from memory) listed about sixty pairs. The pairs below 10^5 are listed in OEIS A002025 / A063990 (cited from memory). The statement itself was checked here by exhaustive computation in Python: a sieve of sigma(n) for all n <= 10^5 gives exactly these 26 numbers with aliquot partner <= 10^5, and no n <= 10^5 has an amicable partner above 10^5.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem amicable_numbers_below_100000 :
    {n : ℕ | n < 100000 ∧ ∃ m : ℕ, m ≠ n ∧
      (n.divisors.sum id - n) = m ∧
      (m.divisors.sum id - m) = n} =
    (({220, 284, 1184, 1210, 2620, 2924, 5020, 5564, 6232, 6368, 10744, 10856,
       12285, 14595, 17296, 18416, 63020, 66928, 66992, 67095, 69615, 71145,
       76084, 79750, 87633, 88730} : Finset ℕ) : Set ℕ) := by
  sorry

end LefebvreVariations
