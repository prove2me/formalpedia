-- Prove2me | Theorems.hex_9a.hex_a3.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_below_1e12
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid_below_1e12
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T16:29:35.381057+00:00
-- url     : https://prove2.me/theorems/9aa30739-0f6c-5855-8dc8-87c3da311f04
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table, rows 18–49
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes, zero-indexed. For each of the 32 pairs $(s,g)$ in the list, and every $n$ with $p_n < s$, the next prime gap satisfies $p_{n+1} - p_n < g$. These are rows 18–49 of the first-occurrence maximal-gap table (OEIS A002386/A005250), a sub-range of the table below $4\cdot 10^{18}$.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table_mid, rows 18–49. Maximal prime gaps: OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to 4e18: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033-2060, https://doi.org/10.1090/S0025-5718-2013-02787-1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid_below_1e12 :
    ∀ r ∈ ([
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    ] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
