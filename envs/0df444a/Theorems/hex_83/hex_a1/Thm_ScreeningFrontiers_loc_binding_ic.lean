-- Prove2me | Theorems.hex_83.hex_a1.Thm_ScreeningFrontiers_loc_binding_ic
-- name    : ScreeningFrontiers.loc_binding_ic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:33.642086+00:00
-- url     : https://prove2.me/theorems/83a1c7c5-1ccb-55f1-8675-4a5c36266aa3
-- title:
--   Binding local downward IC constraints give a fully IC mechanism
-- statement:
--   Let $t_0 < \dots < t_{n-1}$ be types and $b_0, \dots, b_{n-1}$ allocations such that $w(b_j,\cdot) - w(b_i,\cdot)$ is nondecreasing along the types for $i \le j$ and each $w(b_i, \cdot)$ is nondecreasing along the types. Define the indirect utilities and payments by
--   $$U_i = \sum_{k < i} \bigl(w(b_k, t_{k+1}) - w(b_k, t_k)\bigr), \qquad q_i = w(b_i, t_i) - U_i ,$$
--   so $U_0 = 0$ and every local downward IC constraint binds. Then:
--
--   1. the mechanism $(b_i, q_i)$ is incentive compatible: $w(b_j, t_i) - q_j \le U_i$ for all $i, j$;
--   2. it is individually rational: $U_i \ge 0$;
--   3. $U_i \le w(b_i, t_i) - w(b_i, t_0)$.
--
--   This is the standard step closing the proof sketch of Theorem 5: a monotone allocation with binding local downward IC constraints satisfies all IC constraints.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, end of the proof sketch of Theorem 5, p. 26

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Binding local downward IC implies full IC** (arXiv:2602.20087v2, end of the proof sketch of
Theorem 5, p. 26). Let `b 0, …, b (n-1)` be allocations assigned to types `t 0 < ⋯ < t (n-1)` such
that `w (b j) − w (b i)` is nondecreasing along the types whenever `i ≤ j` (weakly increasing
differences along the assignment) and every `w (b i)` is nondecreasing along the types. Define the
indirect utilities by `U 0 = 0` and `U (i+1) = U i + w(b i, t (i+1)) − w(b i, t i)` (every local
downward IC constraint binds), and the payments `q i = w(b i, t i) − U i`. Then the mechanism is
IC and IR on the types, and `U i ≤ w(b i, t i) − w(b i, t 0)`. -/
theorem loc_binding_ic {β : Type*} (n : ℕ) (t : ℕ → ℝ) (ht : ∀ i j, i < j → j < n → t i < t j)
    (w : β → ℝ → ℝ) (b : ℕ → β)
    (hID : ∀ i j, i ≤ j → j < n → ∀ k l, k ≤ l → l < n →
      w (b j) (t k) - w (b i) (t k) ≤ w (b j) (t l) - w (b i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (b i) (t k) ≤ w (b i) (t l)) :
    (∀ i < n, ∀ j < n, w (b j) (t i) - (w (b j) (t j) -
        ∑ k ∈ Finset.range j, (w (b k) (t (k + 1)) - w (b k) (t k))) ≤
        ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k))) ∧
    (∀ i < n, 0 ≤ ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k))) ∧
    (∀ i < n, ∑ k ∈ Finset.range i, (w (b k) (t (k + 1)) - w (b k) (t k)) ≤
        w (b i) (t i) - w (b i) (t 0)) := by sorry

end ScreeningFrontiers
