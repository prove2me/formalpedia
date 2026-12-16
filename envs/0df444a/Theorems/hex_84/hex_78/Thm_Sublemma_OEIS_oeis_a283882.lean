-- Prove2me | Theorems.hex_84.hex_78.Thm_Sublemma_OEIS_oeis_a283882
-- name    : Sublemma.OEIS.oeis_a283882
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:10.454468+00:00
-- url     : https://prove2.me/theorems/84783452-31a2-513a-8da9-0376cab199d6
-- title:
--   A283882 and a negative predicted term
-- statement:
--   For the recursion $a(m)=\max(0,m+67)$ for $m\le0$ and $a(m)=a(m-a(m-1))+a(m-a(m-2))$ for $m>0$, do the four proposed tables by residue modulo five hold on $[35,72]$, $[78,1245]$, $[1251,309192]$ and $[309336,19047817368]$?
-- source:
--   https://oeis.org/A283882

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Definitions.hex_40.hex_53.Def_Sublemma_Defs_oeis_a283882

set_option autoImplicit false

open Sublemma.Defs.oeis_a283882
open Problem

namespace Sublemma.OEIS
theorem oeis_a283882 : (∀ n : ℕ,
      (35 ≤ 5 * n → 5 * n ≤ 72 → a (5 * n) = 138 * (n : ℤ) - 759) ∧
      (35 ≤ 5 * n + 1 → 5 * n + 1 ≤ 72 → a (5 * n + 1) = 5) ∧
      (35 ≤ 5 * n + 2 → 5 * n + 2 ≤ 72 → a (5 * n + 2) = 138) ∧
      (35 ≤ 5 * n + 3 → 5 * n + 3 ≤ 72 → a (5 * n + 3) = 3) ∧
      (35 ≤ 5 * n + 4 → 5 * n + 4 ≤ 72 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (78 ≤ 5 * n → 5 * n ≤ 1245 → a (5 * n) = 1311) ∧
      (78 ≤ 5 * n + 1 → 5 * n + 1 ≤ 1245 → a (5 * n + 1) = 3) ∧
      (78 ≤ 5 * n + 2 → 5 * n + 2 ≤ 1245 → a (5 * n + 2) = 5) ∧
      (78 ≤ 5 * n + 3 → 5 * n + 3 ≤ 1245 → a (5 * n + 3) = 1311 * (n : ℤ) - 17181) ∧
      (78 ≤ 5 * n + 4 → 5 * n + 4 ≤ 1245 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (1251 ≤ 5 * n → 5 * n ≤ 309192 → a (5 * n) = 5) ∧
      (1251 ≤ 5 * n + 1 → 5 * n + 1 ≤ 309192 →
        a (5 * n + 1) = 19047817435 * (n : ℤ) - 1178393232110703) ∧
      (1251 ≤ 5 * n + 2 → 5 * n + 2 ≤ 309192 → a (5 * n + 2) = 5) ∧
      (1251 ≤ 5 * n + 3 → 5 * n + 3 ≤ 309192 → a (5 * n + 3) = 19047817435) ∧
      (1251 ≤ 5 * n + 4 → 5 * n + 4 ≤ 309192 → a (5 * n + 4) = 3)) ∧
    (∀ n : ℕ,
      (309336 ≤ 5 * n → 5 * n ≤ 19047817368 → a (5 * n) = 5) ∧
      (309336 ≤ 5 * n + 1 → 5 * n + 1 ≤ 19047817368 →
        a (5 * n + 1) = 309258 * (n : ℤ) - 76697295) ∧
      (309336 ≤ 5 * n + 2 → 5 * n + 2 ≤ 19047817368 → a (5 * n + 2) = 5) ∧
      (309336 ≤ 5 * n + 3 → 5 * n + 3 ≤ 19047817368 → a (5 * n + 3) = 309258) ∧
      (309336 ≤ 5 * n + 4 → 5 * n + 4 ≤ 19047817368 → a (5 * n + 4) = 3)) := by sorry
end Sublemma.OEIS
