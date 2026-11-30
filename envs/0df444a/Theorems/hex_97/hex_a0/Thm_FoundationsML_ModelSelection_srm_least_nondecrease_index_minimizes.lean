-- Prove2me | Theorems.hex_97.hex_a0.Thm_FoundationsML_ModelSelection_srm_least_nondecrease_index_minimizes
-- name    : FoundationsML.ModelSelection.srm_least_nondecrease_index_minimizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:39:07.975276+00:00
-- url     : https://prove2.me/theorems/97a04b63-beb0-53bf-a9c8-27f12d2d4e8d
-- title:
--   SRM index search: the first non-decrease of $\min_{H_k}F_k$ is the minimizer, but bisection needs unimodality
-- statement:
--   The minimizing SRM index is the first index at which the SRM objective stops decreasing; bisection needs more than the book's assumption (Section 4.3, p. 67).
--
--   For a nested family $(H_k)_{k\ge1}$ write $g(k)=\min_{h\in H_k}F_k(h)$ for the optimal SRM objective at index $k$. The book assumes that "if $g(k)\le g(k+1)$ for some $k$, then indices beyond $k+1$ need not be inspected", that is,
--   $$g(k)\le g(k+1)\ \Longrightarrow\ g(k)\le g(j)\quad\text{for all }j\ge k.\qquad(\mathrm A)$$
--   It then claims that the minimizing index $k^*$ can be found by a binary search in $[1,k_{\max}]$.
--
--   1. **The minimizer.** Let $g:\mathbb N\to\mathbb R$ satisfy (A), and let $k^*\ge1$ be the least index with $g(k^*)\le g(k^*+1)$, i.e. $g(j)>g(j+1)$ for $1\le j<k^*$. Then $$g(k^*)\le g(j)\qquad\text{for all }j\ge1.$$
--   2. **Bisection gap.** Assumption (A) alone does not make the predicate $P(k):\ g(k)\le g(k+1)$ monotone in $k$. There is $g$ satisfying (A) with $P(1),P(2)$ false, $P(3)$ true, $P(4)$ false, $P(k)$ true for all $k\ge5$, and $g(3)<g(5)$. A bisection over $[1,8]$ that probes $P(4)$, finds it false, and moves right returns the index $5$, which is not a minimizer of $g$.
--
--   Hence binary search is valid under the stronger unimodality assumption that $P$ is upward closed, i.e. $g$ decreases strictly up to $k^*$ and is non-decreasing afterwards. Under (A) alone, the minimizer is still characterized by part 1 and can be found by a linear scan up to the first non-decrease.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, remark on binary search for the minimizing index k* (p. 67)

import Mathlib

namespace FoundationsML.ModelSelection

/-- SRM index search (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, Section 4.3, p. 67). Write `g k = min_{h ∈ H_k} F_k(h)` and assume, as the book does, that
`g k ≤ g (k+1)` implies `g k ≤ g j` for all `j ≥ k`. (1) The least index `k*` with
`g k* ≤ g (k*+1)` minimizes `g` over all indices `≥ 1`. (2) The predicate `g k ≤ g (k+1)` need not
be monotone in `k` under this assumption, so bisection on it can return a non-minimizing index. -/
theorem srm_least_nondecrease_index_minimizes :
    (∀ g : ℕ → ℝ, (∀ k, 1 ≤ k → g k ≤ g (k + 1) → ∀ j, k ≤ j → g k ≤ g j) →
      ∀ kstar, 1 ≤ kstar → g kstar ≤ g (kstar + 1) →
        (∀ j, 1 ≤ j → j < kstar → ¬ g j ≤ g (j + 1)) →
        ∀ j, 1 ≤ j → g kstar ≤ g j) ∧
    (∃ g : ℕ → ℝ, (∀ k, 1 ≤ k → g k ≤ g (k + 1) → ∀ j, k ≤ j → g k ≤ g j) ∧
      ¬ g 1 ≤ g 2 ∧ ¬ g 2 ≤ g 3 ∧ g 3 ≤ g 4 ∧ ¬ g 4 ≤ g 5 ∧
      (∀ k, 5 ≤ k → g k ≤ g (k + 1)) ∧ g 3 < g 5) := by sorry

end FoundationsML.ModelSelection
