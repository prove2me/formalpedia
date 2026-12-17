-- Prove2me | Theorems.hex_cb.hex_d8.Thm_Sublemma_OEIS_oeis_a375888
-- name    : Sublemma.OEIS.oeis_a375888
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:46.677615+00:00
-- url     : https://prove2.me/theorems/cbd83dc8-aa42-59e1-bcfb-842fe4e76702
-- title:
--   A375888: Rectangular array: row n shows all k such that n is the number of rises in the trajectory of k in the Collat...
-- statement:
--   # A375888: Rectangular array: row n shows all k such that n is the number of rises in the trajectory of k in the Collatz problem.
--
--   Source: https://oeis.org/A375888
--   Credit: @xor2k
--
--   Clark Kimberling (Sep 11 2024), in the comment section of A375888:
--     Assuming that the Collatz conjecture (also known as the 3x+1 conjecture) is true, this is a
--     permutation of the positive integers; viz., every positive integer occurs exactly once.
--     Conjecture: every row contains a pair of consecutive integers.
--
--   Formalized: the sentence `Conjecture: every row contains a pair of consecutive integers.` The first
--   sentence is conditional on the Collatz conjecture (an open problem) and is NOT formalized; the
--   statement below does not depend on the Collatz conjecture.
--
--   Conventions:
--   * `T(x) = x/2` for even `x` and `3x + 1` for odd `x`. The trajectory of `k` is
--     `k, T(k), T(T(k)), ...` up to and including the first occurrence of `1`, as in the Mathematica
--     program of the entry (NestWhileList of T while the value is > 1). A rise is a positive difference
--     of consecutive entries of the trajectory (Count of the positive Differences in that program).
--   * `InRow n k` says: the trajectory of `k` reaches `1`, first after `m` steps, and exactly `n` of
--     the `m` differences are positive. For `k = 0` this never holds (`T(0) = 0`), so rows consist of
--     positive integers; a `k` whose trajectory would not reach `1` is in no row.
--   * Rows are indexed by the number of rises `n = 0, 1, 2, ...` as in the name of the entry (row 0 is
--     the powers of 2). The crossreferences of the entry call the same rows 1, 2, 3, ...; the claim
--     `every row` is the same for both numberings.
--   * A pair of consecutive integers in row `n`: some `k` with `k` and `k + 1` both in row `n`.
--
--   Numerical check: a Python copy of the definition (rows read by antidiagonals as in the Mathematica
--   program) gives 1, 2, 5, 4, 10, 3, 8, 20, 6, 17, 16, 21, 12, 34, 11, 32, 40, 13, 35, 22, 7, 64, 42,
--   24, 68, 23, 14, 9, ...; compared with DATA: identical for all 66 terms of the entry. Smallest pairs
--   k, k+1 in rows 0..9: k = 1, 20, 12, 34, 22, 14, 18, 49, 65, 86.
-- source:
--   https://oeis.org/A375888

import Mathlib
import Definitions.hex_9f.hex_24.Def_Sublemma_Rem_oeis_a375888

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a375888 : ∀ n : ℕ, ∃ k : ℕ, InRow n k ∧ InRow n (k + 1) := by sorry
end Sublemma.OEIS
