-- Prove2me | Theorems.hex_50.hex_16.Thm_ChoresWMMS_proxy_cost_values
-- name    : ChoresWMMS.proxy_cost_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:56.056052+00:00
-- url     : https://prove2.me/theorems/5016f99e-2e7c-57d4-b526-c16526411b22
-- title:
--   Proxy cost $v^\star_i(e_h)$ equals $w_q$ on block $q$ and $0$ beyond
-- statement:
--   This verifies that the formal proxy cost agrees with the case-by-case definition of $v^\star_i$ on p. 12 of the paper.
--
--   Let the groups be $G_1,\dots,G_k$, with group weights $w_1>\dots>w_k$, sizes $n_1,\dots,n_k$, and $L_i=(W_1+\dots+W_{i-1})/w_i$. The paper defines, for a delegating agent $a_i$ and an item index $h$,
--
--   $$
--   v^\star_i(e_h)=\begin{cases}
--   w_i, & h\le L_i+n_i,\\
--   w_{i+1}, & L_i+n_i<h\le L_i+n_i+n_{i+1},\\
--   \ \vdots & \\
--   w_k, & L_i+n_i+\dots+n_{k-1}<h\le L_i+n_i+\dots+n_k,\\
--   0, & h>L_i+n_i+\dots+n_k.
--   \end{cases}
--   $$
--
--   The theorem states, for every instance, every group index $i$ and every $h$:
--
--   1. if $i\le q\le k$ and $h\le L_i+n_i+\dots+n_q$, and either $q=i$ or $L_i+n_i+\dots+n_{q-1}<h$, then $v^\star_i(e_h)=w_q$;
--   2. if $h>L_i+n_i+\dots+n_k$, then $v^\star_i(e_h)=0$.
--
--   Together these are exactly the rows of the display: item 1 with $q=i$ is the first row, item 1 with $q>i$ gives the middle rows, and item 2 is the last row.
--
--   **Formalization Note** `proxyCost I r h` is defined as $w_q$ for the smallest group index $q\in[r,k]$ with $h\le L_r+n_r+\dots+n_q$, and $0$ if no such $q$ exists. This theorem checks that this compact definition reproduces the paper's display. $L_r$ is the real number `threshold I r`, and no assumption on the instance is needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, pp. 11-12: definition of the proxy cost v*_i(e_h) = w_i for h <= L_i + n_i, w_{i+1} for L_i + n_i < h <= L_i + n_i + n_{i+1}, ..., w_k for L_i + n_i + ... + n_{k-1} < h <= L_i + n_i + ... + n_k, and 0 for h > L_i + n_i + ... + n_k

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem proxy_cost_values {n m : ℕ} (I : Instance (Fin n) (Fin m)) (r h : ℕ) :
    (∀ q : ℕ, r ≤ q → q ≤ numGroups I →
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) →
      (q = r ∨ threshold I r + ∑ s ∈ Icc r (q - 1), (groupSize I s : ℝ) < h) →
      proxyCost I r h = groupWeight I q) ∧
    (threshold I r + ∑ s ∈ Icc r (numGroups I), (groupSize I s : ℝ) < h →
      proxyCost I r h = 0) := by sorry

end ChoresWMMS
