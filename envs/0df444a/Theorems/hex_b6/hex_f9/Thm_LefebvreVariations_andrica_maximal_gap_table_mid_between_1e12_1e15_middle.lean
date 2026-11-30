-- Prove2me | Theorems.hex_b6.hex_f9.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_between_1e12_1e15_middle
-- name    : LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15_middle
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T17:30:19.16871+00:00
-- url     : https://prove2.me/theorems/b6f91830-24b0-5a46-acd7-1e691e907180
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table, primes $2.61\cdot10^{12}$ to $4.28\cdot10^{13}$
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes in zero-based indexing. This theorem is the part of the first-occurrence maximal-gap table verification that concerns primes in the interval $[2614941710599,\,42842283925351)$.
--
--   For every row $(s,g)$ among the eleven rows $50$–$60$ of the table and every $n$ with
--   $$2614941710599 \le p_n < 42842283925351, \qquad p_n < s,$$
--   the next prime gap satisfies
--   $$p_{n+1}-p_n < g.$$
--
--   On this range the maximal gap is controlled by the first table entry whose start exceeds $p_n$: it is $<674$ below $7177162611713$, $<716$ below $13829048559701$, $<766$ below $19581334192423$, and $<778$ below $42842283925351$.
--
--   The range is a sub-interval of the exhaustive prime-gap computation of Oliveira e Silva, Herzog and Pardi up to $4\cdot 10^{18}$.
-- source:
--   Rows 50–60 of the first-occurrence maximal-gap table, OEIS A002386 (starting primes) and A005250 (gaps). Exhaustive computation to $4\cdot 10^{18}$: T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4*10^18, Math. Comp. 83 (2014) 2033–2060, https://doi.org/10.1090/S0025-5718-2013-02787-1. Range restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_mid_between_1e12_1e15_middle :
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
      ∀ n : ℕ, 2614941710599 ≤ Nat.nth Nat.Prime n →
        Nat.nth Nat.Prime n < 42842283925351 →
        Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
