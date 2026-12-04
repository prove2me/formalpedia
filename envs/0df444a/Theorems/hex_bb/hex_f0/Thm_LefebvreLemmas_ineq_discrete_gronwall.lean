-- Prove2me | Theorems.hex_bb.hex_f0.Thm_LefebvreLemmas_ineq_discrete_gronwall
-- name    : LefebvreLemmas.ineq_discrete_gronwall
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.571753+00:00
-- url     : https://prove2.me/theorems/bbf0b46d-0d01-5da2-915d-62573a0e97e5
-- title:
--   Discrete gronwall
-- statement:
--   Let $(u_n)$ be a sequence of nonnegative reals and $(a_n)$ a real sequence with $u_{n+1} \le (1 + a_n)\, u_n$ for all $n$. Then for every $n$,
--   $$u_n \le u_0 \exp\Big(\sum_{k<n} a_k\Big).$$
--   (Discrete Grönwall inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Discrete Gronwall inequality. Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_discrete_gronwall (u a : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n, u (n + 1) ≤ (1 + a n) * u n) (n : ℕ) :
    u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k) := by sorry

end LefebvreLemmas
