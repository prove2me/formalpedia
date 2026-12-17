-- Prove2me | Theorems.hex_67.hex_ee.Thm_Sublemma_OEIS_oeis_a129833
-- name    : Sublemma.OEIS.oeis_a129833
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:43.360848+00:00
-- url     : https://prove2.me/theorems/67eedd0d-e7a7-5fe9-b6fa-b04242b642ef
-- title:
--   A129833: a(n) = Sum_{k=0..n} binomial(n+1, k+1) * binomial(n, k) * k!
-- statement:
--   # A129833: a(n) = Sum_{k=0..n} binomial(n+1, k+1) * binomial(n, k) * k!
--
--   Source: https://oeis.org/A129833
--   Credit: @gaudinfrederic
--
--   Conjectures (R. J. Mathar, in the comments of A129833): the sequence satisfies
--   the two linear recurrences
--
--     `(n+1)*a(n) - n*(2*n+5)*a(n-1) + (n-1)*(n^2+6*n+3)*a(n-2)
--        - (n-2)*(3*n^2-2)*a(n-3) + (n-2)*(n-3)*(3*n-4)*a(n-4)
--        - (n-4)*(n-3)^2*a(n-5) = 0`,
--
--     `(n+1)*(n^2-4*n+2)*a(n) - n*(2*n^3-5*n^2-6*n+3)*a(n-1)
--        + n*(n-1)*(n^3-2*n^2-2*n-2)*a(n-2)
--        - (n-2)*(n^2-2*n-1)*(n-1)^2*a(n-3) = 0`.
--
--   ## Encoding
--
--   * `a` is defined over `ℕ`; the recurrences are stated over `ℤ` since they have
--     negative coefficients.
--   * The source gives no explicit ranges; following the convention used in the
--     other formalized D-finite conjectures, each recurrence is quantified from
--     the smallest `n` for which all its terms are defined: `n ≥ 5` for the first
--     (`a (n - 5)` occurs) and `n ≥ 3` for the second (`a (n - 3)` occurs).
--     Both were checked against the OEIS data for `n ≤ 10`.
-- source:
--   https://oeis.org/A129833

import Mathlib
import Definitions.hex_fd.hex_cc.Def_Sublemma_Rem_oeis_a129833

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a129833 :
    (∀ n : ℕ, 5 ≤ n →
      (n + 1 : ℤ) * a n - (n : ℤ) * (2 * n + 5 : ℤ) * a (n - 1) +
        (n - 1 : ℤ) * ((n : ℤ) ^ 2 + 6 * n + 3) * a (n - 2) -
        (n - 2 : ℤ) * (3 * (n : ℤ) ^ 2 - 2) * a (n - 3) +
        (n - 2 : ℤ) * ((n : ℤ) - 3) * (3 * n - 4 : ℤ) * a (n - 4) -
        ((n : ℤ) - 4) * ((n : ℤ) - 3) ^ 2 * a (n - 5) = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      (n + 1 : ℤ) * ((n : ℤ) ^ 2 - 4 * n + 2) * a n -
        (n : ℤ) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 6 * n + 3) * a (n - 1) +
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 - 2 * (n : ℤ) ^ 2 - 2 * n - 2) * a (n - 2) -
        ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 2 * n - 1) * ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0) := by sorry
end Sublemma.OEIS
