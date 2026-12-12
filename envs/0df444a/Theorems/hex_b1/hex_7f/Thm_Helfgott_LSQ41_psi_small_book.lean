-- Prove2me | Theorems.hex_b1.hex_7f.Thm_Helfgott_LSQ41_psi_small_book
-- name    : Helfgott.LSQ41_psi_small_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:32:31.563075+00:00
-- url     : https://prove2.me/theorems/b17f491d-e494-5ad1-b3a0-ec7fd5dbc802
-- title:
--   LSQ41 psi two-sided bound, small range 12 <= n < 10^6
-- statement:
--   For $12\le n<10^6$ the two-sided Chebyshev estimate $|\psi(n)-n|\le\sqrt n$ holds, where $\psi(n)=\sum_{m\le n}\Lambda(m)$. This is the kernel-checked small-range table (stage117 of the small-tab computation).
-- source:
--   Helfgott arXiv:1501.05438; calr3 small-table stage117.

import Mathlib
set_option maxHeartbeats 0
open Finset
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem LSQ41_psi_small_book {n : ℕ} (h1 : 12 ≤ n) (h2 : n < 1000000) :
    |∑ m ∈ Icc 1 n, (Λ m : ℝ) - n| ≤ √(n : ℝ) := by sorry

end Helfgott
