-- Prove2me | Theorems.hex_ce.hex_06.Thm_ChoresWMMS_claim_13_lp_last
-- name    : ChoresWMMS.claim_13_lp_last
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:55:48.167663+00:00
-- url     : https://prove2.me/theorems/ce06a089-0180-5bfc-84c2-5a96e8b4dbee
-- title:
--   Theorem 4 LP last constraint: some agent of $G_k$ has ratio $\ge 1-\beta_{k-1}$
-- statement:
--   This is the last constraint of the linear program that closes the proof of Theorem 4 (Appendix C.1, p. 34):
--
--   $$
--   \alpha_k\ \ge\ 1-\beta_{k-1},\qquad \alpha_k=\max_{a\in G_k}\frac{v_k(X_a)}{w_k}.
--   $$
--
--   Consider the Theorem 4 instance with $\Delta=2^k$ and $k\ge2$. Let $X$ be a fractional allocation with fractions $f(a,e)$, and let $\beta_{k-1}$ be the fraction of $M^2_k$ held by $G_{k-1}$. Assume that the items of $M^2_k$ are held only by agents of $G_{k-1}\cup G_k$. In the paper this follows from Observations 1 and 2. Then some agent $a$ of the last group $G_k$ satisfies
--
--   $$
--   1-\beta_{k-1}\ \le\ \frac{v_k(X_a)}{w_k}.
--   $$
--
--   The reason is that $G_k$ keeps the remaining $1-\beta_{k-1}$ share of $M^2_k$. Each item of $M^2_k$ costs $w_k$ to $G_k$, so this share is worth $(1-\beta_{k-1})W_k$ to the group. Some agent's ratio is at least the group average.
--
--   **Formalization Note** `fracCost (thm4Instance k) X a` is $v_k(X_a)$, `T4.weight k k` is $w_k$, and `betaShare k X (k-1)` is $\beta_{k-1}$. The proof uses the platform theorems `ChoresWMMS.claim_13_share_split`, `ChoresWMMS.group_average_ratio` and `ChoresWMMS.thm4_instance_counts`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, p. 34: closing linear program, constraint 'α_k ≥ 1 - β_{k-1}', with α_i = max_{a_{i,j} ∈ G_i} v_{i,j}(X_{i,j})/w_i.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_lp_last (k : ℕ) (hk : 2 ≤ k) (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzM : ∀ a e, T4.isM2 k e = true → T4.agentGroup a ≠ k - 1 → T4.agentGroup a ≠ k →
      X.f a e = 0) :
    ∃ a, T4.agentGroup a = k ∧
      1 - betaShare k X (k - 1) ≤ fracCost (thm4Instance k) X a / T4.weight k k := by sorry

end ChoresWMMS
