-- Prove2me | Theorems.hex_50.hex_41.Thm_ChoresWMMS_lemma_2_item_divides
-- name    : ChoresWMMS.lemma_2_item_divides
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:35:00.513553+00:00
-- url     : https://prove2.me/theorems/5041b05b-7528-501e-a0d4-97ccc26736fd
-- title:
--   Lemma 2 step: $2w_i$ divides $w_j$ for $j<i$
-- statement:
--   This is the divisibility fact used in the proof of Lemma 2 (Section 5.1, p. 17): "the value of any item in $B_i$ is $2w_i$, which divides each $w_j$ with $j<i$."
--
--   Consider the instance of Theorem 4 with $k\ge2$ groups and $\Delta=2^k$. The weights are $w_1=1$ and
--   $$w_i=\frac{2^{i-2}}{n_i}=\frac{2^{i-2}}{\Delta^{i-1}}\qquad(i\ge2).$$
--   For all indices $1\le j<i$ there is a positive integer $c$ such that
--
--   $$
--   w_j=c\cdot 2w_i .
--   $$
--
--   In fact $c=2^{(k-1)(i-1)}$ when $j=1$, and $c=2^{(k-1)(i-j)-1}$ when $j\ge2$.
--
--   This is what allows the items of $B_i$, each of cost $2w_i$ to an agent of $G_i$, to be distributed among the agents of $G_1\cup\dots\cup G_{i-1}$ so that every such agent receives cost exactly equal to her weight. That distribution is the first bullet of the WMMS partition for $G_i$ in the proof of Lemma 2.
--
--   **Formalization Note** The weights are `T4.weight k i` from the definition of the Theorem 4 instance, with 1-based group indices. The statement does not require $i\le k$, since the weight formula makes sense for every $i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, proof of Lemma 2, p. 17: 'This is possible since the value of any item in B_i is 2w_i, which divides each w_j with j < i.' (weights from p. 16: w_1 = 1, w_i = 2^{i-2}/n_i, n_i = Delta^{i-1}, Delta = 2^k).

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

theorem lemma_2_item_divides (k : ℕ) (hk : 2 ≤ k) (i j : ℕ) (hj : 1 ≤ j) (hji : j < i) :
    ∃ c : ℕ, 1 ≤ c ∧ T4.weight k j = (c : ℝ) * (2 * T4.weight k i) := by sorry

end ChoresWMMS
