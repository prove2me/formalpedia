-- Prove2me | Theorems.hex_d6.hex_f6.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_first_rows
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid_first_rows
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-28T16:29:32.450858+00:00
-- url     : https://prove2.me/theorems/d6f67123-54e3-57db-a665-0a5d48be0f4f
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table, rows 14–17
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes, zero-indexed. For each of the 4 pairs $(s,g)$ in the list, and every $n$ with $p_n < s$, the next prime gap satisfies $p_{n+1} - p_n < g$. These are rows 14–17 of the first-occurrence maximal-gap table (OEIS A002386/A005250), a sub-range of the table below $4\cdot 10^{18}$.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table_mid, rows 14–17. Maximal prime gaps: OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to 4e18: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033-2060, https://doi.org/10.1090/S0025-5718-2013-02787-1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid_first_rows :
    ∀ r ∈ ([
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    ] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
