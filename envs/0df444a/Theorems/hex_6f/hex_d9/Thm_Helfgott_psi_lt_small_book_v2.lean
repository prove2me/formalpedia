-- Prove2me | Theorems.hex_6f.hex_d9.Thm_Helfgott_psi_lt_small_book_v2
-- name    : Helfgott.psi_lt_small_book_v2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T03:24:01.675813+00:00
-- url     : https://prove2.me/theorems/6fd968f3-fbbb-592f-84a0-aa58ebacd50c
-- title:
--   Chebyshev psi upper bound in the medium range n <= 10^17
-- statement:
--   For natural numbers n with 1 <= n <= 10^17, psi(n) = sum_{m<=n} Lambda(m) < 1.03883 n. This is the medium-range explicit Chebyshev bound [H, (2.12)-(2.15)], proved from the kernel-checked table for n <= 700 and the two-sided explicit-formula estimate |psi(n) - n| <= cW8(n) sqrt(n) for larger n, where cW8 is a kernel-checked piecewise rational upper bound. Source: calr3/ternary-goldbach Prelim/LambdaMu.lean.
-- source:
--   calr3/ternary-goldbach Prelim/LambdaMu.lean psi_lt_small_prime; platform nodes LSQ41_psi_two_sidedx2 and Helfgott_SmallPsi700.

import Mathlib
import Definitions.hex_e7.hex_ea.Def_Helfgott_LambdaHelpers2

namespace Helfgott

theorem psi_lt_small_book_v2 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 10 ^ 17) :
    psiN n < 1.03883 * n := by sorry

end Helfgott
