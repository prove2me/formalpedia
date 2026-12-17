-- Prove2me | Theorems.hex_96.hex_f7.Thm_Sublemma_OEIS_oeis_a265310
-- name    : Sublemma.OEIS.oeis_a265310
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:05.473148+00:00
-- url     : https://prove2.me/theorems/96f70058-f855-5a2b-9b0c-598722b9d643
-- title:
--   Fixed points of the factorial divisibility sequence A265310
-- statement:
--   # Fixed points of the factorial divisibility sequence A265310
--
--   Source: https://oeis.org/A265310 (OEIS Foundation, CC BY-SA 4.0).
--
--   For positive n, a(n) is the least positive k for which the product of all
--   positive divisors of n divides k!. The conjecture in the entry states
--   that a(n) = n exactly for primes, twice primes, and the numbers 1, 8, 9.
--   The least-positive-index condition is expressed by IsLeast.
-- source:
--   https://oeis.org/A265310 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Definitions.hex_cc.hex_ed.Def_Sublemma_Rem_oeis_a265310

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a265310 : ∀ n : ℕ, 0 < n →
    (IsLeast {k : ℕ | 0 < k ∧ divisorProduct n ∣ k.factorial} n ↔
      n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = 2 * p) ∨ n = 1 ∨ n = 8 ∨ n = 9) := by sorry
end Sublemma.OEIS
