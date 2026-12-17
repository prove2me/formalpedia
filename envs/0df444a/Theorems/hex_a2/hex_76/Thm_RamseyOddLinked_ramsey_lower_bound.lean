-- Prove2me | Theorems.hex_a2.hex_76.Thm_RamseyOddLinked_ramsey_lower_bound
-- name    : RamseyOddLinked.ramsey_lower_bound
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T01:21:14.007656+00:00
-- url     : https://prove2.me/theorems/a2765186-cf17-522c-9888-6ecdad7770ff
-- title:
--   Karamchedu-Klawe 2022 — general lower bound
-- statement:
--   Karamchedu-Klawe (2022): the expression max{2n+2m+2p-1, n+m+3p+1} is a lower bound for the Ramsey number for all n,m,p>=2 (a colouring below it avoids a monochromatic copy). A proved literature result.
-- source:
--   https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/ramsey-number-odd-linked-double-stars.lean

import Mathlib
import Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs

namespace RamseyOddLinked
theorem ramsey_lower_bound :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p →
      max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) ∈
        lowerBounds (ramseyOrders (oddLinkedDoubleStar n m p)) := by sorry
end RamseyOddLinked
