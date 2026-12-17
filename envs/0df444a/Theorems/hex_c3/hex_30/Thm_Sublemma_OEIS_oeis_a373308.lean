-- Prove2me | Theorems.hex_c3.hex_30.Thm_Sublemma_OEIS_oeis_a373308
-- name    : Sublemma.OEIS.oeis_a373308
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:36.80852+00:00
-- url     : https://prove2.me/theorems/c3300f6b-9742-5f8c-91fc-f17b127e1935
-- title:
--   The cube of the signed Thue–Morse generating function
-- statement:
--   # The cube of the signed Thue–Morse generating function
--
--   Source: https://oeis.org/A373308 (Paul D. Hanna, OEIS Foundation, CC BY-SA 4.0).
--   For the coefficient of x^n, all factors after the first n+1 have no effect.
--   A001285 gives 1 or 2 according as the sum of the binary digits is even or odd.
--   A000695 lists the numbers whose base-four digits are all zero or one, beginning
--   with zero. The equation n+1=3b automatically excludes b=0.
-- source:
--   https://oeis.org/A373308 (Paul D. Hanna, OEIS Foundation, CC BY-SA 4.0).

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic
import Definitions.hex_f0.hex_37.Def_Sublemma_Rem_oeis_a373308

set_option autoImplicit false

open Problem
open Polynomial

namespace Sublemma.OEIS
theorem oeis_a373308 : (∀ n : ℕ, a (3*n) ≡ thue n [ZMOD 3] ∧ 3 ∣ a (3*n+1) ∧ 3 ∣ a (3*n+2)) ∧
    (∀ n : ℕ, a n = 0 ↔ zeroIndex (n+1)) := by sorry
end Sublemma.OEIS
