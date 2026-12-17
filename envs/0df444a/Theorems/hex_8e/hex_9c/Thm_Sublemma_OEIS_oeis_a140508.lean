-- Prove2me | Theorems.hex_8e.hex_9c.Thm_Sublemma_OEIS_oeis_a140508
-- name    : Sublemma.OEIS.oeis_a140508
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:55.702204+00:00
-- url     : https://prove2.me/theorems/8e9c78d8-470f-5daf-acba-8bc14812a3c8
-- title:
--   A140508: Mobius transform applied twice to A001414.
-- statement:
--   # A140508: Mobius transform applied twice to A001414.
--
--   Source: https://oeis.org/A140508
--   Credit: @agchua
--
--   Entry by Mats Granvik, Jun 30 2008. Offset 1.
--
--   A001414(n) = sopfr(n) is the sum of the primes dividing n, with repetition (A001414(1) = 0).
--   The Mobius transform of f is n -> Sum_{d | n} mu(n/d) * f(d), and A140508 is this transform
--   applied twice to A001414.
--
--   Comment of the entry, verbatim:
--   Mobius transform applied once to A120007. Except for first term and zero divided by zero,
--   this sequence gives A008683 as:
--   mu(n) = -a(n)/abs(a(n)) through the conjecture in A140254.
--
--   The statement: for every n >= 2 (all terms except the first), a(n) = 0 exactly when
--   mu(n) = 0 (these are the zero divided by zero cases), and when a(n) /= 0 we have
--   mu(n) = -a(n)/|a(n)| (an exact integer division).
-- source:
--   https://oeis.org/A140508

import Mathlib
import Definitions.hex_40.hex_4c.Def_Sublemma_Rem_oeis_a140508

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a140508 : ∀ n : ℕ, 2 ≤ n →
    (a n = 0 ↔ ArithmeticFunction.moebius n = 0) ∧
    (a n ≠ 0 → ArithmeticFunction.moebius n = -a n / |a n|) := by sorry
end Sublemma.OEIS
