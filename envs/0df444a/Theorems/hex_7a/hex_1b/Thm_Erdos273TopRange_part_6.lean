-- Prove2me | Theorems.hex_7a.hex_1b.Thm_Erdos273TopRange_part_6
-- name    : Erdos273TopRange.part_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:00.727132+00:00
-- url     : https://prove2.me/theorems/7a1bcc65-b992-5ac2-90d7-52bb06c4346a
-- title:
--   Erdős 273, top range, part 6 of 14: few shifted-prime divisors for $797$-smooth $M\in[3050000,3175000)$
-- statement:
--   Let $M$ be a natural number with $3050000\le M<3175000$, all of whose prime factors are less than $797$, and which is not one of the values 3063060, 3076920, 3084480, 3088800, 3104640, 3112200, 3144960, 3160080. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 6 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_6 (M : ℕ) (hlo : 3050000 ≤ M) (hhi : M < 3175000)
    (hexc : M ∉ ([3063060, 3076920, 3084480, 3088800, 3104640, 3112200, 3144960, 3160080] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
