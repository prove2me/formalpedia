-- Prove2me | Theorems.hex_bd.hex_d4.Thm_ChoresWMMS_ELB_recipient_cost_arithmetic
-- name    : ChoresWMMS.ELB.recipient_cost_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:17:51.762469+00:00
-- url     : https://prove2.me/theorems/bdd4cf48-79db-512b-8f23-6e3d95df1be8
-- title:
--   Recipient costs $1/n_i\le\chi\mu_i$ and $t\le\chi\mu_1$ (Lemma 5.6)
-- statement:
--   Recipient costs in the explicit $\chi$-WMMS allocation of $I_{t,K}$ (proof of Lemma 5.6).
--
--   In the instance $I_{t,K}$, group $G_i$ has $n_i=2^{i-1}$ agents, block $M_j$ has $n_j$ chores, and an agent of $G_i$ has cost $v_i(h)=1/\max\{n_i,n_j\}$ for $h\in M_j$ (equation (26)). Let $t,i\ge1$, $\chi>0$, and suppose the WMMS lower bounds of Lemma 5.6 hold: $\mu_i\ge 1/(\chi n_i)$ and $\mu_1\ge t/\chi$. Then:
--
--   1. $n_{i+t-1}=2^{t-1}n_i$, so block $M_{i+t-1}$ splits into exactly $2^{t-1}$ chores per agent of $G_i$;
--   2. each such agent receives cost
--   $$
--   2^{t-1}\cdot\frac{1}{\max\{n_i,n_{i+t-1}\}}=\frac1{n_i};
--   $$
--   3. $1/n_i\le\chi\mu_i$;
--   4. the root agent, who receives the first $t$ blocks, has cost $\sum_{j=1}^{t} n_j\cdot\frac{1}{\max\{1,n_j\}}=t$;
--   5. $t\le\chi\mu_1$.
--
--   These are the bookkeeping steps of the allocation that proves the upper bound $\gamma(I_{t,K})\le\chi=g^{t-1}$ in Theorem 5.2: every recipient's cost is within a factor $\chi$ of its WMMS.
--
--   **Formalization Note** Block and group indices are 1-based as in the source, and the root's sum is indexed by $j-1\in\{0,\dots,t-1\}$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 5.6 / upper bound of Theorem 5.2, p. 14: 'Give the first t blocks to the root. Its load is t ≤ χµ1. For each 2 ≤ i ≤ K − t + 1, give block M_{i+t−1} to group G_i, with exactly 2^{t−1} items per agent. This is integral because n_{i+t−1} = 2^{t−1} n_i. Each recipient's cost is 1/n_i ≤ χµ_i.'

import Mathlib

namespace ChoresWMMS.ELB

open Finset

theorem recipient_cost_arithmetic (t i : ℕ) (ht : 1 ≤ t) (hi : 1 ≤ i) (χ μi μ1 : ℝ) (hχ : 0 < χ)
    (hμi : 1 / (χ * (2 : ℝ) ^ (i - 1)) ≤ μi) (hμ1 : (t : ℝ) / χ ≤ μ1) :
    (2 : ℕ) ^ ((i + t - 1) - 1) = 2 ^ (t - 1) * 2 ^ (i - 1) ∧
    (2 : ℝ) ^ (t - 1) * (1 / max ((2 : ℝ) ^ (i - 1)) ((2 : ℝ) ^ ((i + t - 1) - 1)))
      = 1 / (2 : ℝ) ^ (i - 1) ∧
    1 / (2 : ℝ) ^ (i - 1) ≤ χ * μi ∧
    (∑ j ∈ range t, (2 : ℝ) ^ j * (1 / max 1 ((2 : ℝ) ^ j))) = t ∧
    (t : ℝ) ≤ χ * μ1 := by sorry

end ChoresWMMS.ELB
