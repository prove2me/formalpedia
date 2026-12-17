-- Prove2me | Theorems.hex_68.hex_08.Thm_Sublemma_OEIS_oeis_a209934
-- name    : Sublemma.OEIS.oeis_a209934
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:39.682564+00:00
-- url     : https://prove2.me/theorems/68084bae-6af6-5ca0-a7fb-66eea2119f8e
-- title:
--   A209934: first value to occur consecutively in the sequence b_n
-- statement:
--   # A209934: first value to occur consecutively in the sequence b_n
--
--   Source: https://oeis.org/A209934
--   Author of the entry: Daniel Tisdale, Mar 15 2012.
--
--   Name: a(n) is the first value to occur consecutively in the sequence b_n defined by
--   p_2k(b_n(k)) = p_k(n)^2, k=1,2,3,..., where p_k(n) is the n-th k-almost prime.
--
--   Conjecture (from the entry): "Conjecture: Each sequence b_n repeats indefinitely.
--   (Example: for n=3, b_n = 9, 8, 8, 8, 8, 8, .... It looks like b_3(k) is 8 for all k > 1.)"
--
--   Formalization notes.
--   * A k-almost prime has exactly k prime factors counted with multiplicity, i.e.
--     `m.primeFactorsList.length = k` (this is bigomega; for k ≥ 1 it excludes 0 and 1).
--   * `p k n` is the n-th k-almost prime, n ≥ 1 (offset 1), as `Nat.nth` at index n - 1.
--   * `b n k` is the index (starting at 1) of `p k n ^ 2` in the list of 2k-almost primes:
--     one more than the number of 2k-almost primes smaller than `p k n ^ 2`. Since
--     `p k n ^ 2` has exactly 2k prime factors, this is the unique index b with
--     `p (2 * k) b = p k n ^ 2`.
--   * "b_n repeats indefinitely" is read as: b_n is eventually constant, i.e. from some k on
--     all terms equal (as in the example b_3(k) = 8 for all k > 1). It is stated for every
--     n ≥ 1, with a threshold K ≥ 1 (k runs over 1, 2, 3, ...).
-- source:
--   https://oeis.org/A209934

import Mathlib
import Definitions.hex_ef.hex_85.Def_Sublemma_Rem_oeis_a209934

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a209934 : ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → b n k = b n K := by sorry
end Sublemma.OEIS
