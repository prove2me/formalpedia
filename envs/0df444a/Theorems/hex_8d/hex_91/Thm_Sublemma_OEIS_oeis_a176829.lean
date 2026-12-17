-- Prove2me | Theorems.hex_8d.hex_91.Thm_Sublemma_OEIS_oeis_a176829
-- name    : Sublemma.OEIS.oeis_a176829
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:58.279749+00:00
-- url     : https://prove2.me/theorems/8d91c4d3-1a5b-5280-b63d-200987fccf09
-- title:
--   A176829: Quadratic convolution recurrence a(0) = 1, a(1) = 3, a(n+1) = sum a(p)*a(n-p) + n
-- statement:
--   # A176829: Quadratic convolution recurrence a(0) = 1, a(1) = 3, a(n+1) = sum a(p)*a(n-p) + n
--
--   Source: https://oeis.org/A176829
--
--   Conjecture (R. J. Mathar):
--   For all `n ≥ 5`,
--   `(n + 1) * a(n) + (-7*n + 2) * a(n - 1) + (7*n - 5) * a(n - 2)`
--   `+ (7*n - 26) * a(n - 3) + 4 * (-4*n + 17) * a(n - 4) + 8 * (n - 5) * a(n - 5) = 0`.
--
--   Conventions:
--   - Offset: `0`, with initial terms `1, 3, 7, 25, 95, 393, 1711, ...`.
--   - Computed in `ℤ` via structural recursion accumulating the prefix list `[a 0, ..., a n]`.
-- source:
--   https://oeis.org/A176829

import Mathlib
import Definitions.hex_20.hex_e9.Def_Sublemma_Rem_oeis_a176829

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a176829 :
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℤ) + 1) * a n
      + (-7 * (n : ℤ) + 2) * a (n - 1)
      + (7 * (n : ℤ) - 5) * a (n - 2)
      + (7 * (n : ℤ) - 26) * a (n - 3)
      + 4 * (-4 * (n : ℤ) + 17) * a (n - 4)
      + 8 * ((n : ℤ) - 5) * a (n - 5) = 0 := by sorry
end Sublemma.OEIS
