-- Prove2me | Theorems.hex_b6.hex_43.Thm_Erdos273TopRange_part_12
-- name    : Erdos273TopRange.part_12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:01.34014+00:00
-- url     : https://prove2.me/theorems/b64313a1-af58-5f72-b0e3-03cc8812f5a9
-- title:
--   Erdős 273, top range, part 12 of 14: few shifted-prime divisors for $797$-smooth $M\in[3700000,3800000)$
-- statement:
--   Let $M$ be a natural number with $3700000\le M<3800000$, all of whose prime factors are less than $797$, and which is not one of the values 3706560, 3712800, 3727080, 3734640, 3742200, 3767400, 3769920, 3783780. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 12 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_12 (M : ℕ) (hlo : 3700000 ≤ M) (hhi : M < 3800000)
    (hexc : M ∉ ([3706560, 3712800, 3727080, 3734640, 3742200, 3767400, 3769920, 3783780] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
