-- Prove2me | Theorems.hex_65.hex_86.Thm_LefebvreLemmas_ineq_abel_inequality
-- name    : LefebvreLemmas.ineq_abel_inequality
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.352529+00:00
-- url     : https://prove2.me/theorems/6586a416-8b39-5186-9647-17bd6d0f2958
-- title:
--   Abel inequality
-- statement:
--   Let $(b_k)_{k \ge 0}$ be a nonincreasing sequence of nonnegative reals, $(a_k)$ a real sequence, $n \ge 1$, and suppose the partial sums $S_k = \sum_{j<k} a_j$ satisfy $m \le S_k \le M$ for $1 \le k \le n$. Then
--   $$m\, b_0 \;\le\; \sum_{k=0}^{n-1} a_k b_k \;\le\; M\, b_0.$$
--   (Abel's inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Abel's inequality (N. H. Abel, 1826). Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_abel_inequality (a b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (m M : ℝ)
    (hb : ∀ k, b (k + 1) ≤ b k) (hb0 : ∀ k, 0 ≤ b k)
    (hS : ∀ k, 1 ≤ k → k ≤ n →
      m ≤ ∑ j ∈ Finset.range k, a j ∧ ∑ j ∈ Finset.range k, a j ≤ M) :
    m * b 0 ≤ ∑ k ∈ Finset.range n, a k * b k ∧ ∑ k ∈ Finset.range n, a k * b k ≤ M * b 0 := by sorry

end LefebvreLemmas
