-- Prove2me | Theorems.hex_84.hex_b3.Thm_Sublemma_OEIS_oeis_a056243
-- name    : Sublemma.OEIS.oeis_a056243
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:03.050513+00:00
-- url     : https://prove2.me/theorems/84b3742e-f2ff-5dd6-ae31-5919f6a0fdd0
-- title:
--   A056243: Third diagonal of triangle A056242.
-- statement:
--   # A056243: Third diagonal of triangle A056242.
--
--   Source: https://oeis.org/A056243
--   Credit: @vivanpoddar
--
--   The sequence (offset 3) begins 1, 9, 41, 146, 456, 1312, 3568, 9312, ...
--   A056242 is the triangle T(n,k) of the numbers of k-part order-consecutive partitions of {1,...,n};
--   it is taken here through the explicit formula of that entry (formula (11) of Hwang and Mallows),
--   T(n,k) = Sum_{j=0..k-1} (-1)^(k-1-j)*binomial(k-1, j)*binomial(n+2j-1, 2j), and the third diagonal is
--   a(n) = T(n, n-2) for n >= 3 (this is the formula of Pab Ter in the present entry). For the
--   generating function a(n) is 0 for n < 3.
--
--   Conjecture (Colin Barker, Mar 20 2012): a(n) = 2^(-6+n)*(32-35*n+9*n^2).
--   G.f.: x^3*(1+3*x-x^2)/(1-2*x)^3.
--   The closed form is stated over the rationals for n >= 3 (the offset), the generating function as
--   the identity G(x) * (1-2x)^3 = x^3*(1+3x-x^2) between formal power series over the integers.
-- source:
--   https://oeis.org/A056243

import Mathlib
import Definitions.hex_74.hex_e5.Def_Sublemma_Rem_oeis_a056243

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a056243 :
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 6) * (32 - 35 * (n : ℚ) + 9 * (n : ℚ) ^ 2)) ∧
    PowerSeries.mk a * (1 - 2 * X) ^ 3 = X ^ 3 * (1 + 3 * X - X ^ 2) := by sorry
end Sublemma.OEIS
