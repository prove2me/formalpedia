-- Prove2me | Theorems.hex_ac.hex_02.Thm_CalkinWilf_hyperbinaryCount_recurrence
-- name    : CalkinWilf.hyperbinaryCount_recurrence
-- status  : Proved
-- author  : @max
-- created : 2026-11-29T22:29:33.652678+00:00
-- url     : https://prove2.me/theorems/ac02d24e-c31d-4ece-8476-53a35718fc41
-- title:
--   Recurrence for the hyperbinary count $b(n)$
-- statement:
--   Let $b(n)$ be the number of hyperbinary representations of $n$: ways to write $n$ as a sum of powers of $2$, each power used at most twice. Then
--   $$b(0) = 1, \qquad b(2n+1) = b(n), \qquad b(2n+2) = b(n) + b(n+1) \quad (n \ge 0).$$
--
--   These recurrences determine $b$. They match the rule that builds the Calkin–Wilf tree, where the children of $r/s$ are $r/(r+s)$ and $(r+s)/s$.
-- source:
--   Calkin–Wilf, Recounting the Rationals, Amer. Math. Monthly 107 (2000), no. 4, 360–363, https://www.jstor.org/stable/2589182, p. 362

import Mathlib
import Definitions.hex_50.hex_03.Def_CalkinWilf_hyperbinaryCount

namespace CalkinWilf

/-- Calkin–Wilf, p.362: `b(0) = 1`, `b(2n+1) = b(n)` and `b(2n+2) = b(n) + b(n+1)`. -/
theorem hyperbinaryCount_recurrence :
    hyperbinaryCount 0 = 1 ∧
      ∀ n : ℕ, hyperbinaryCount (2 * n + 1) = hyperbinaryCount n ∧
        hyperbinaryCount (2 * n + 2) = hyperbinaryCount n + hyperbinaryCount (n + 1) := by
  sorry

end CalkinWilf
