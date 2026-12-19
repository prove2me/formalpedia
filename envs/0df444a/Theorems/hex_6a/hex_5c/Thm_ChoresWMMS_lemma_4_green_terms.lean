-- Prove2me | Theorems.hex_6a.hex_5c.Thm_ChoresWMMS_lemma_4_green_terms
-- name    : ChoresWMMS.lemma_4_green_terms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:57:53.880849+00:00
-- url     : https://prove2.me/theorems/6a5c40a5-00a7-544b-aa67-8ff63f40dc4e
-- title:
--   Lemma 4: the LP keeps the green terms; $\min_k\kappa_k\le\min_k r_k\le\max\{1,\min_k\kappa_k\}$
-- statement:
--   This justifies the passage from Table 9 to the linear program in the full proof of Lemma 4 (Appendix D.1, pp. 35–36): "For each allocation in Table 9, we color the agent(s) whose bundles may reach the unfairness ratio in green. The worst-case approximation ratio of our algorithm, denoted by $t$, is achieved for particular $0\le a,b,c,d\le1$ such that all these allocations have unfairness ratios at least $t$." The program (LP) keeps only the green terms.
--
--   Let $w_1\ge w_2>0$ and let $a,b,c,d$ be real numbers. For each of the eight candidate allocations $(A_1,A_2)$ of Table 9, let
--
--   $$
--   r_k=\max\Big\{\frac{v_1(A_1)}{w_1},\frac{v_2(A_2)}{w_2}\Big\}
--   $$
--
--   be its unfairness ratio, computed from the bundle values of Table 9. Let $\kappa_k$ be the right-hand side of the $k$-th constraint of the program, for example $\kappa_1=(1-b)\frac{w_1}{w_2}+c$. Then:
--
--   1. $\kappa_k\le r_k$ for every $k$;
--   2. $r_k\le\max\{1,\kappa_k\}$ for every $k$, because the dropped (non-green) terms are $1$, $1$ and $w_2/w_1\le1$;
--   3. $\min_k\kappa_k\le\min_k r_k\le\max\{1,\min_k\kappa_k\}$.
--
--   Thus the best of the eight allocations has unfairness $\min_k r_k$, and this coincides with the program's objective $\min_k\kappa_k$ whenever the latter is at least $1$, as it is at the optimum $t^*=f(w_1/w_2)\ge1$. So the program's optimal value is exactly the worst-case ratio of the algorithm.
--
--   **Formalization Note** The eight ratios and constraint right-hand sides are written as vectors `r κ : Fin 8 → ℝ`, in the order of Table 9 and of the program. The minima are `Finset.inf'`. No bounds on $a,b,c,d$ are needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix D.1, full proof of Lemma 4, pp. 35-36: Table 9 (candidate allocations) and 'For each allocation in Table 9, we color the agent(s) whose bundles may reach the unfairness ratio in green ... the approximation ratio of our algorithm is the optimal value of the following program LP'.

import Mathlib

namespace ChoresWMMS

open Finset

theorem lemma_4_green_terms (w₁ w₂ a b c d : ℝ) (hw₂ : 0 < w₂) (hw : w₂ ≤ w₁) :
    let r : Fin 8 → ℝ := ![
      max (w₁ / w₁) (((1 - b) * w₁ + c * w₂) / w₂),
      max ((a * w₁ + d * w₂) / w₁) (w₂ / w₂),
      max ((a * w₁ + (1 - d) * w₂) / w₁) (((1 - b) * w₁ + (1 - c) * w₂) / w₂),
      max (((1 - a) * w₁ + d * w₂) / w₁) ((b * w₁ + c * w₂) / w₂),
      max (((1 - a) * w₁ + (1 - d) * w₂) / w₁) (w₁ / w₂),
      max (w₂ / w₁) ((b * w₁ + (1 - c) * w₂) / w₂),
      max ((w₁ + (1 - d) * w₂) / w₁) ((1 - b) * w₁ / w₂),
      max (((1 - a) * w₁ + w₂) / w₁) (b * w₁ / w₂)]
    let κ : Fin 8 → ℝ := ![
      (1 - b) * w₁ / w₂ + c,
      a + d * w₂ / w₁,
      max (a + (1 - d) * w₂ / w₁) (1 - c + (1 - b) * w₁ / w₂),
      max (1 - a + d * w₂ / w₁) (b * w₁ / w₂ + c),
      max ((1 - a) + (1 - d) * w₂ / w₁) (w₁ / w₂),
      b * w₁ / w₂ + 1 - c,
      max (1 + (1 - d) * w₂ / w₁) ((1 - b) * w₁ / w₂),
      max (1 - a + w₂ / w₁) (b * w₁ / w₂)]
    (∀ k, κ k ≤ r k) ∧ (∀ k, r k ≤ max 1 (κ k)) ∧
      univ.inf' univ_nonempty κ ≤ univ.inf' univ_nonempty r ∧
      univ.inf' univ_nonempty r ≤ max 1 (univ.inf' univ_nonempty κ) := by sorry

end ChoresWMMS
