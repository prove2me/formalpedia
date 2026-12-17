-- Prove2me | Theorems.hex_bf.hex_48.Thm_Sublemma_OEIS_oeis_a113572
-- name    : Sublemma.OEIS.oeis_a113572
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:22.402863+00:00
-- url     : https://prove2.me/theorems/bf486ad5-cbb6-5a09-8c4f-960743dba93b
-- title:
--   OEIS A113572: least n-digit multiple of n with a prime/composite digit pattern
-- statement:
--   # OEIS A113572: least n-digit multiple of n with a prime/composite digit pattern
--
--   Source: https://oeis.org/A113572
--   Credit: @unserus
--
--   OEIS: "a(5*t)=0, for all t>1. [...] There are no other zero terms below
--   a(10000). Conjecture: No other term is zero."
--
--   A113572(n) is the least `n`-digit multiple of `n` whose most significant digit
--   is 1 and whose `r`-th digit (counted from the left, 2 ≤ r ≤ n) is prime when `r`
--   is prime and composite when `r` is not prime; it is 0 when no such number
--   exists.
--
--   The conjecture says: for every `n ≥ 1` that is not `5 * t` with `t > 1`,
--   such an `n`-digit multiple of `n` exists. The `r`-th digit from the left of `m`
--   is `(Nat.digits 10 m).reverse.getD (r - 1) 0` (`Nat.digits` is little-endian).
--   "Composite digit" means `1 < d ∧ ¬ d.Prime`.
-- source:
--   https://oeis.org/A113572

import Mathlib
import Definitions.hex_3d.hex_c0.Def_Sublemma_Rem_oeis_a113572

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a113572 :
    ∀ n : ℕ, 1 ≤ n → (¬ ∃ t, 1 < t ∧ n = 5 * t) → ∃ m, n ∣ m ∧ GoodDigits n m := by sorry
end Sublemma.OEIS
