-- Prove2me | Theorems.hex_4e.hex_87.Thm_Sublemma_OEIS_oeis_a256852
-- name    : Sublemma.OEIS.oeis_a256852
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:21.63548+00:00
-- url     : https://prove2.me/theorems/4e8716a4-0628-5f6d-900f-21e3ecca091d
-- title:
--   A256852: Number of ways to write prime(n) = a^2 + b^4.
-- statement:
--   # A256852: Number of ways to write prime(n) = a^2 + b^4.
--
--   Source: https://oeis.org/A256852
--   Credit: @bnb9001
--
--   The sequence has offset 1, with prime(1) = 2. The representations use positive integers `a` and
--   `b`, as the data show (a(1) = 1 from 2 = 1^2 + 1^4, and a(7) = 2 from 17 = 4^2 + 1^4 = 1^2 + 2^4).
--   Since `a^2 ≤ p` and `b^4 ≤ p`, it is enough to count pairs with `1 ≤ a, b ≤ p`.
--
--   Conjecture: a(n) ≤ 2. Jonathan Sondow notes that the conjecture is true, by the uniqueness part
--   of Fermat's two-squares theorem.
-- source:
--   https://oeis.org/A256852

import Mathlib
import Definitions.hex_b9.hex_8b.Def_Sublemma_Rem_oeis_a256852

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a256852 : ∀ n : ℕ, 1 ≤ n → a n ≤ 2 := by sorry
end Sublemma.OEIS
