-- Prove2me | Theorems.hex_d2.hex_14.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_between_1e12_1e15
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T16:29:35.522088+00:00
-- url     : https://prove2.me/theorems/d2142fff-b9da-5dc2-a691-016472f44280
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table, rows 50–60
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes, zero-indexed. For each of the 11 pairs $(s,g)$ in the list, and every $n$ with $p_n < s$, the next prime gap satisfies $p_{n+1} - p_n < g$. These are rows 50–60 of the first-occurrence maximal-gap table (OEIS A002386/A005250), a sub-range of the table below $4\cdot 10^{18}$.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table_mid, rows 50–60. Maximal prime gaps: OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to 4e18: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033-2060, https://doi.org/10.1090/S0025-5718-2013-02787-1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid_between_1e12_1e15 :
    ∀ r ∈ ([
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    ] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
