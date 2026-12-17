-- Prove2me | Theorems.hex_8d.hex_27.Thm_Sublemma_MO_mo_351457
-- name    : Sublemma.MO.mo_351457
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:44.135604+00:00
-- url     : https://prove2.me/theorems/8d2746e6-db70-5870-9de4-d92f7762aa65
-- title:
--   Primes p with gcd(p, S(p)) > 1, where S is the sum of remainders
-- statement:
--   # Primes p with gcd(p, S(p)) > 1, where S is the sum of remainders
--
--   Source: https://mathoverflow.net/questions/351457
--   Credit: @zarnab222-dev
--
--   This states the initial segment p <= 2161 of an assertion of the source. With the sum of
--   remainders S(n) = sum_{k=1}^{n} (n mod k), the source states: The sequence of primes p that
--   satisfy the condition gcd(p, S(p)) > 1 starts as 2, 11, 17, 2161. Stated here: for every
--   natural number p <= 2161, p is a prime with gcd(p, S(p)) > 1 exactly when p is one of
--   2, 11, 17, 2161. Here n mod k is the natural-number remainder and gcd is Nat.gcd.
-- source:
--   https://mathoverflow.net/questions/351457

import Mathlib
import Definitions.hex_72.hex_9e.Def_Sublemma_Rem_mo_351457

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_351457 : ∀ p ≤ 2161,
    (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by sorry
end Sublemma.MO
