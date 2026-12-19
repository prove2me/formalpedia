-- Prove2me | Theorems.hex_9b.hex_06.Thm_ChoresWMMS_dyadic_budget_remainder
-- name    : ChoresWMMS.dyadic_budget_remainder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:42:01.834725+00:00
-- url     : https://prove2.me/theorems/9b06df0e-96e2-5def-9f0b-e62d66b7f819
-- title:
--   Dyadic costs never overshoot the budget $3w$ (Claim 2)
-- statement:
--   Dyadic costs never overshoot a budget of $3w$ (proof of Claim 2).
--
--   Let $w>0$ and let $p_0\le p_1\le p_2\le\cdots$ be a nondecreasing sequence of natural numbers, so the item costs
--   $$
--   c_j=\frac{w}{2^{p_j}}
--   $$
--   are nonincreasing powers-of-two fractions of $w$. Fix $n$ and suppose that, before each of the first $n$ items is added, the running total is strictly below the budget:
--   $$
--   \sum_{j<k}c_j<3w\qquad(k<n).
--   $$
--   Then
--   $$
--   \sum_{j<n}c_j\le 3w .
--   $$
--
--   This is the arithmetic core of Claim 2 in the analysis of Algorithm 1 for canonical instances. An agent $a_{i,j}$ receives only items with cost at most $w_i$, in nonincreasing order of cost, each a power-of-two fraction of $w_i$, and only while her current cost is below $3w_i$. The proof shows inductively that $3w_i-v_{i,j}([1,h])$ is a nonnegative integer multiple of $v_{i,j}(o_h)$. Hence the final bundle costs at most $3w_i$.
-- source:
--   Li, Wang, Xing, Constant Weighted Maximin Share Approximations for Chores (arXiv:2510.06581v2), Section 4.1, proof of Claim 2, pp. 9-10: 'it suffices to show that after allocating o_h to a_{i,j}, 3w_i − v_{i,j}([1, h]) is a non-negative multiple of v_{i,j}(o_h). ... (3w_i − w_i/2^p)/(w_i/2^p) = 3·2^p − 1 ... (q·v_{i,j}(o_{h−1}) − v_{i,j}(o_{h−1})/2^p)/(v_{i,j}(o_{h−1})/2^p) = q·2^p − 1'

import Mathlib

namespace ChoresWMMS

open Finset

theorem dyadic_budget_remainder (w : ℝ) (hw : 0 < w) (p : ℕ → ℕ) (hp : Monotone p) (n : ℕ)
    (hrun : ∀ k < n, ∑ j ∈ range k, w / 2 ^ (p j) < 3 * w) :
    ∑ j ∈ range n, w / 2 ^ (p j) ≤ 3 * w := by sorry

end ChoresWMMS
