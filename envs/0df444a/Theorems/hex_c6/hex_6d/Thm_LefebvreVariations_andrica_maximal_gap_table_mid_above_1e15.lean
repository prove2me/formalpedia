-- Prove2me | Theorems.hex_c6.hex_6d.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_above_1e15
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid_above_1e15
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T16:29:38.541539+00:00
-- url     : https://prove2.me/theorems/c66d7fd0-dfd5-540f-b480-f7eff1080958
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table, rows 61–74
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes, zero-indexed. For each of the 14 pairs $(s,g)$ in the list, and every $n$ with $p_n < s$, the next prime gap satisfies $p_{n+1} - p_n < g$. These are rows 61–74 of the first-occurrence maximal-gap table (OEIS A002386/A005250), a sub-range of the table below $4\cdot 10^{18}$.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table_mid, rows 61–74. Maximal prime gaps: OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to 4e18: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033-2060, https://doi.org/10.1090/S0025-5718-2013-02787-1.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid_above_1e15 :
    ∀ r ∈ ([
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476),
    ] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
