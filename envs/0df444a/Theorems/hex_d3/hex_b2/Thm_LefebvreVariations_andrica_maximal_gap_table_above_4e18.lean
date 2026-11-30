-- Prove2me | Theorems.hex_d3.hex_b2.Thm_LefebvreVariations_andrica_maximal_gap_table_above_4e18
-- name    : LefebvreVariations.andrica_maximal_gap_table_above_4e18
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T15:31:55.629476+00:00
-- url     : https://prove2.me/theorems/d3b2a301-4bfc-44a4-9475-e15016b30545
-- title:
--   Lefebvre's variations, No. 325 — maximal-gap table above $4\cdot 10^{18}$
-- statement:
--   This is the upper part of the first-occurrence maximal-prime-gap table, above $4\cdot 10^{18}$. Let $p_0<p_1<\cdots$ be the primes in zero-based indexing. For each of the six pairs $(s,g)$
--   $$(5733241593241196731,1488),\ (6787988999657777797,1510),\ (15570628755536096243,1526),$$
--   $$(17678654157568189057,1530),\ (18361375334787046697,1550),\ (18361375334787046698,1551),$$
--   and for every $n$ with $p_n<s$, the next prime gap satisfies $p_{n+1}-p_n<g$. In particular the last row is the sentinel $s=B+1$, $g=1551$ with $B=18361375334787046697$ the start of the 80th maximal gap: it says that every gap starting at a prime $\le B$ is at most $1550$. The first five rows are the 75th through 79th first-occurrence maximal gaps of OEIS A002386/A005250; the range up to the 80th gap is the one used by Visser's verification of Andrica's inequality.
-- source:
--   Restriction of Prove2Me theorem LefebvreVariations.andrica_maximal_gap_table, rows 75-80. Maximal prime gaps: OEIS A002386 and A005250. Extension beyond 4e18 and table up to 2^64: M. Visser, Verifying the Firoozbakht, Nicholson, and Farhadian conjectures up to the 81st maximal prime gap, Mathematics 7 (2019) 691, arXiv:1904.00499, and the exhaustive search reported there (September 2018).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem andrica_maximal_gap_table_above_4e18 :
    ∀ r ∈ ([
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  sorry

end LefebvreVariations
