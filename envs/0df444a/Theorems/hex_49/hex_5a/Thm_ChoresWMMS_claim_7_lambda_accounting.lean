-- Prove2me | Theorems.hex_49.hex_5a.Thm_ChoresWMMS_claim_7_lambda_accounting
-- name    : ChoresWMMS.claim_7_lambda_accounting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:59:10.573482+00:00
-- url     : https://prove2.me/theorems/495aa039-f753-5b6f-8fc5-b6d36a19b647
-- title:
--   Claim 7 proof: $X_{i+1}\le\bar X_i+2W_i$ and $\sum W+\sum X_i+L_{r_2}w_{r_2}\le\sum 3W_i$
-- statement:
--   This is the accounting for the $\lambda$-labeled items at the end of the proof of Claim 7 (Section 4.2), stated as an inequality between real numbers.
--
--   Let $R\ge2$ (the paper's $R = r_2-1$). Let $W_1,\dots,W_R\ge0$ be the group totals, $X_2,\dots,X_R$ the total proxy costs of the sets $S^i_\lambda$, $G$ the total cost of the $\gamma$-labeled items, and $T$ the cost bound $L_{r_2}w_{r_2}$ for the remaining items. Write $\bar X_i = W_1+\dots+W_{i-1}-X_i$. Assume:
--
--   1. $X_i\le W_i$ for $2\le i\le R$ (since $|S^i_\lambda|\le n_i$);
--   2. $X_i\le W_1+\dots+W_{i-1}$ for $2\le i\le R$ (since $|S^i_\lambda|<L_i$, by Claim 1);
--   3. $G\le W_1+\dots+W_R$ and $T\le W_1+\dots+W_R$.
--
--   Then:
--
--   1. $X_{i+1}\le \bar X_i+2W_i$ for $2\le i<R$, the inductive step of the proof;
--   2. $T\le \bar X_R+2W_R$;
--   3. the paper's final chain holds:
--   $$G+\sum_{i=2}^{R}X_i+T\;\le\;\sum_{i=1}^{R}W_i+W_1+\sum_{i=2}^{R}2W_i\;\le\;\sum_{i=1}^{R}3W_i .$$
--
--   With the strict inequalities of the paper, this gives $v^\star_{r_1}([1,L_{r_2}])^{w_{r_2}}<3W_1+\dots+3W_{r_2-1}$, the second inequality of Claim 7.
--
--   **Formalization Note** The indices are natural numbers. The sums are over `Finset.Icc` / `Finset.Ico`, and $\bar X_i$ is written out as $\sum_{j\in[1,i)}W_j-X_i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 14, proof of Claim 7: 'If X_i < W_i and bar X_i = W_1 + ... + W_{i-1} - X_i >= 0, then for S^{i+1}_lambda, the total cost X_{i+1} is less than L_{i+1} w_{i+1} = W_1 + ... + W_i = bar X_i + X_i + W_i <= bar X_i + 2W_i ... L_{r_2} w_{r_2} = W_1 + ... + W_{r_2-1} <= bar X_{r_2-1} + 2W_{r_2-1}', and the final displayed chain ending in sum_{i=1}^{r_2-1} 3W_i

import Mathlib

namespace ChoresWMMS

open Finset

theorem claim_7_lambda_accounting (W X : ℕ → ℝ) (G T : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hW : ∀ i, 0 ≤ W i)
    (hXW : ∀ i ∈ Icc 2 R, X i ≤ W i)
    (hXL : ∀ i ∈ Icc 2 R, X i ≤ ∑ j ∈ Ico 1 i, W j)
    (hG : G ≤ ∑ i ∈ Icc 1 R, W i)
    (hT : T ≤ ∑ i ∈ Icc 1 R, W i) :
    (∀ i ∈ Icc 2 R, i + 1 ≤ R →
      X (i + 1) ≤ (∑ j ∈ Ico 1 i, W j - X i) + 2 * W i) ∧
    T ≤ (∑ j ∈ Ico 1 R, W j - X R) + 2 * W R ∧
    G + ∑ i ∈ Icc 2 R, X i + T ≤ ∑ i ∈ Icc 1 R, W i + W 1 + ∑ i ∈ Icc 2 R, 2 * W i ∧
    ∑ i ∈ Icc 1 R, W i + W 1 + ∑ i ∈ Icc 2 R, 2 * W i ≤ ∑ i ∈ Icc 1 R, 3 * W i := by sorry

end ChoresWMMS
