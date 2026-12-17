-- Prove2me | Theorems.hex_74.hex_17.Thm_Sublemma_OEIS_oeis_a396354
-- name    : Sublemma.OEIS.oeis_a396354
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:38.356999+00:00
-- url     : https://prove2.me/theorems/74177568-f783-5c5f-a717-bff90b7fda65
-- title:
--   OEIS A396354
-- statement:
--   # OEIS A396354
--
--   The number of unsatisfiable 3-SAT formulas with `n` variables and 4 clauses
--   in the multiset clause model.
--
--   Conjecture:
--   `a(n) = n * (16*n^6 + 48*n^5 + 340*n^4 + 180*n^3 + 2818*n^2 - 10011*n + 6789) / 18`
--   for `n ≥ 1`.
-- source:
--   https://oeis.org/A396354

import Mathlib
import Definitions.hex_a8.hex_42.Def_Sublemma_Rem_oeis_A396354

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a396354 : ∀ n : ℕ, 1 ≤ n →
    a n = (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by sorry
end Sublemma.OEIS
