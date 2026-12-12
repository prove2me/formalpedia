-- Prove2me | Theorems.hex_a5.hex_52.Thm_QEDE139Steps_sub_inv_odd_den
-- name    : QEDE139Steps.sub_inv_odd_den
-- status  : Proved
-- author  : @entmoot
-- created : 2026-12-12T02:03:01.779647+00:00
-- url     : https://prove2.me/theorems/a552e27d-2ac4-571e-9d47-34bb5d27c809
-- title:
--   Odd denominator after subtracting an odd unit fraction
-- statement:
--   Let $y$ be a rational number whose reduced denominator is odd, and let $n$ be an odd positive integer. Then the reduced denominator of $y - 1/n$ is odd.
--
--   This shows that the odd greedy expansion stays inside rationals with odd denominators after each subtraction.
--
--   **Formalization Note** In Lean, `y.den` is the reduced denominator of `y`, and `(y - 1 / (n : ℚ)).den` is the reduced denominator of the difference. The statement does not require $y$ to be positive.
-- source:
--   Auxiliary lemma for QED-E139, https://floration.github.io/QED/#QED-E139. Not taken from a published reference; formalized by the submitter for use in the odd greedy expansion.

import Mathlib
import Definitions.hex_2e.hex_c9.Def_QED_E139

namespace QEDE139Steps
theorem sub_inv_odd_den (y : ℚ) (n : ℕ) (hy : Odd y.den) (hn : Odd n) : Odd (y - 1 / (n : ℚ)).den := by sorry
end QEDE139Steps
