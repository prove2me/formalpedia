-- Prove2me | Theorems.hex_b3.hex_3f.Thm_RamseyOddLinked_ramsey_eq_large_n
-- name    : RamseyOddLinked.ramsey_eq_large_n
-- status  : Open
-- author  : @LG
-- created : 2026-12-13T01:21:25.790094+00:00
-- url     : https://prove2.me/theorems/b33fa728-215b-54b7-80df-388af6bfb73a
-- title:
--   Karamchedu-Klawe 2022 — equality for n >= 2p+1
-- statement:
--   Karamchedu-Klawe (2022): writing n>=m, equality holds when n>=2p+1. A proved literature partial result (one regime of the conjecture).
-- source:
--   https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/ramsey-number-odd-linked-double-stars.lean

import Mathlib
import Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs

namespace RamseyOddLinked
theorem ramsey_eq_large_n :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p → m ≤ n → 2 * p + 1 ≤ n →
      IsLeast (ramseyOrders (oddLinkedDoubleStar n m p))
        (max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1)) := by sorry
end RamseyOddLinked
