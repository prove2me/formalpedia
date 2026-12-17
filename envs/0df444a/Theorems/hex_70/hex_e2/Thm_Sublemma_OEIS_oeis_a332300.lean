-- Prove2me | Theorems.hex_70.hex_e2.Thm_Sublemma_OEIS_oeis_a332300
-- name    : Sublemma.OEIS.oeis_a332300
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.115483+00:00
-- url     : https://prove2.me/theorems/70e282e1-602a-5a13-9e27-4b10586d7b58
-- title:
--   Prime divisors of Bernoulli numerators at twice a prime
-- statement:
--   # Prime divisors of Bernoulli numerators at twice a prime
--
--   Chai Wah Wu conjectured that every prime p greater than three divides the
--   numerator of the Bernoulli number with index 2p. This implies the upper bound
--   for the least prime factor stated in the entry.
--
--   Source: https://oeis.org/A332300.
-- source:
--   https://oeis.org/A332300.

import Mathlib

set_option autoImplicit false

namespace Sublemma.OEIS
theorem oeis_a332300 : ∀ p : ℕ, p.Prime → 3 < p → (p:ℤ) ∣ (bernoulli (2*p)).num := by sorry
end Sublemma.OEIS
