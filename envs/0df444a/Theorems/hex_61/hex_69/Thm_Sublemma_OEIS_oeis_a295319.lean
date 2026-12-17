-- Prove2me | Theorems.hex_61.hex_69.Thm_Sublemma_OEIS_oeis_a295319
-- name    : Sublemma.OEIS.oeis_a295319
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:23.97081+00:00
-- url     : https://prove2.me/theorems/6169bbf1-6643-5514-b2a2-862c5ff5dc21
-- title:
--   A295319: a(n) is the sum of all n-digit palindromes.
-- statement:
--   # A295319: a(n) is the sum of all n-digit palindromes.
--
--   Source: https://oeis.org/A295319
--   Credit: @Harsha0912
--
--   Conjecture (Harvey P. Dale, Mar 05 2023, in the comments of A295319): all terms after a(1) are
--   of the form 495*10^x where x is any nonnegative integer k such that k != 1 (mod 3).
--
--   Conventions:
--   * The sequence has offset 1. The n-digit numbers are those m with 10^(n-1) <= m < 10^n.
--   * m is a palindrome when its list of decimal digits equals its reverse.
--   * The conjecture is read as: the set of terms a(n) with n >= 2 is exactly the set of numbers
--     495*10^k with k a natural number, k mod 3 different from 1.
-- source:
--   https://oeis.org/A295319

import Mathlib
import Definitions.hex_50.hex_05.Def_Sublemma_Rem_oeis_a295319

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a295319 : {x : ℕ | ∃ n, 2 ≤ n ∧ a n = x} = {x : ℕ | ∃ k, k % 3 ≠ 1 ∧ x = 495 * 10 ^ k} := by sorry
end Sublemma.OEIS
