-- Prove2me | Theorems.hex_62.hex_0f.Thm_Sublemma_OEIS_oeis_a401377
-- name    : Sublemma.OEIS.oeis_a401377
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:06:44.258923+00:00
-- url     : https://prove2.me/theorems/620f4f21-6bce-5363-b840-2a2e92feb279
-- title:
--   Prime factors of divisor sums for consecutive-prime squares
-- statement:
--   # Prime factors of divisor sums for consecutive-prime squares
--
--   Source: https://oeis.org/A401377
--   Conjecture: Antti Karttunen
--
--   The largest divisor of the divisor sum coprime to n has exactly
--   the prime factors of that sum which do not divide n.
-- source:
--   https://oeis.org/A401377

import Mathlib
import Definitions.hex_5e.hex_2e.Def_Sublemma_Rem_oeis_a401377

set_option autoImplicit false

open Problem
open Function
open scoped Classical

namespace Sublemma.OEIS
theorem oeis_a401377 : ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    2 ≤ coprimePrimeCount ((p * q) ^ 2) := by sorry
end Sublemma.OEIS
