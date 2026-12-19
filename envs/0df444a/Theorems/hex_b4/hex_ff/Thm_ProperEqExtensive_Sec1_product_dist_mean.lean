-- Prove2me | Theorems.hex_b4.hex_ff.Thm_ProperEqExtensive_Sec1_product_dist_mean
-- name    : ProperEqExtensive.Sec1.product_dist_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:56:58.515271+00:00
-- url     : https://prove2.me/theorems/b4ffbe68-165b-57a1-927f-6a7f5396b200
-- title:
--   The product distribution on $\{0,1\}^d$ has mean $x$
-- statement:
--   The product distribution on the vertices of the hypercube with given marginals.
--
--   For $x\in\mathbb R^d$ and $A\subseteq[d]$, let $e_A\in\{0,1\}^d$ be the indicator vector of $A$, and let
--   $$\lambda(e_A)=\prod_{i\in A}x[i]\prod_{i\notin A}\bigl(1-x[i]\bigr).$$
--   Then:
--   1. $\sum_{A\subseteq[d]}\lambda(e_A)=1$;
--   2. $\sum_{A\subseteq[d]}\lambda(e_A)\,e_A=x$, that is, $\mathbb E_{s\sim\lambda}[s]=x$;
--   3. if $0\le x[i]\le1$ for all $i$, then $\lambda(e_A)\ge0$ for all $A$, so $\lambda$ is a probability distribution on $\{0,1\}^d$ with mean $x$.
--
--   Item 3 of the outline in Section 1.1 uses this distribution as the initial distribution $\lambda$ in the construction of proper best responses. Since the best-response oracle may return any vector satisfying the coordinate constraints (2), possibly with $\sum_ix[i]\ge1$, the naive distribution placing mass $x[i]$ on $e_i$ is not valid. The product distribution always is, and it has the required expectation.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1, item 3 of the outline after Figure 1 (product distribution assigning prod_{i in A} x[i] prod_{i not in A}(1-x[i]) to e_A), p. 3 (PDF p. 5).

import Mathlib

namespace ProperEqExtensive.Sec1

theorem product_dist_mean (d : ℕ) (x : Fin d → ℝ) :
    (∑ A : Finset (Fin d), (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) = 1 ∧
    (∑ A : Finset (Fin d), ((∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) •
        (fun k => if k ∈ A then (1 : ℝ) else 0)) = x ∧
    ((∀ k, 0 ≤ x k ∧ x k ≤ 1) → ∀ A : Finset (Fin d), 0 ≤ (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) := by
  sorry

end ProperEqExtensive.Sec1
