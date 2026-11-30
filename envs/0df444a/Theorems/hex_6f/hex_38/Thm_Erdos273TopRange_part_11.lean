-- Prove2me | Theorems.hex_6f.hex_38.Thm_Erdos273TopRange_part_11
-- name    : Erdos273TopRange.part_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:03.740621+00:00
-- url     : https://prove2.me/theorems/6f382485-3f92-4caa-9c5e-6c5cc8ad3663
-- title:
--   Erdős 273, top range, part 11 of 14: few shifted-prime divisors for $797$-smooth $M\in[3600000,3700000)$
-- statement:
--   Let $M$ be a natural number with $3600000\le M<3700000$, all of whose prime factors are less than $797$, and which is not one of the values 3603600, 3628800, 3636360, 3659040, 3669120, 3686760. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 11 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_11 (M : ℕ) (hlo : 3600000 ≤ M) (hhi : M < 3700000)
    (hexc : M ∉ ([3603600, 3628800, 3636360, 3659040, 3669120, 3686760] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
