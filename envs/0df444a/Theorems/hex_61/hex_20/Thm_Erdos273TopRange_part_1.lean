-- Prove2me | Theorems.hex_61.hex_20.Thm_Erdos273TopRange_part_1
-- name    : Erdos273TopRange.part_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:00.4019+00:00
-- url     : https://prove2.me/theorems/6120e338-d87f-5f14-adab-fbf94cb6e7b5
-- title:
--   Erdős 273, top range, part 1 of 14: few shifted-prime divisors for $797$-smooth $M\in[2300000,2550000)$
-- statement:
--   Let $M$ be a natural number with $2300000\le M<2550000$, all of whose prime factors are less than $797$, and which is not one of the values 2328480, 2356200, 2358720, 2402400, 2441880, 2457000, 2489760, 2494800, 2506140, 2522520. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 1 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_1 (M : ℕ) (hlo : 2300000 ≤ M) (hhi : M < 2550000)
    (hexc : M ∉ ([2328480, 2356200, 2358720, 2402400, 2441880, 2457000, 2489760, 2494800, 2506140, 2522520] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
