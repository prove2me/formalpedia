-- Prove2me | Theorems.hex_b8.hex_3d.Thm_Sublemma_OEIS_oeis_a213243
-- name    : Sublemma.OEIS.oeis_a213243
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:46.651328+00:00
-- url     : https://prove2.me/theorems/b83df618-387a-5e88-9da0-f6565bc0e8cc
-- title:
--   A213243: Barker's formulas for the number of nonzero cubes in GF(2^n)
-- statement:
--   # A213243: Barker's formulas for the number of nonzero cubes in GF(2^n)
--
--   Source: https://oeis.org/A213243
--   Credit: @ivillar
--
--   A213243 (offset 1): a(n) is the number of nonzero elements of the finite field GF(2^n) that are
--   cubes; data 1, 1, 7, 5, 31, 21, 127, 85, ...
--   Conjectures (Colin Barker, Aug 23 2014), verified by Robert Israel (Apr 22 2016):
--   a(n) = (-1)*((-2+(-1)^n)*(-1+2^n))/3; a(n) = 5*a(n-2) - 4*a(n-4);
--   G.f.: x*(2*x^2+x+1) / ((x-1)*(x+1)*(2*x-1)*(2*x+1)).
--
--   Formalization notes.
--   * GF(2^n) is Mathlib's `GaloisField 2 n`; a(n) is the number of x ≠ 0 in it such that x = y^3
--     for some y in the field.
--   * The closed form is an identity of rational numbers, for n ≥ 1. The recurrence is stated for
--     n ≥ 5, i.e. wherever all three terms exist (offset 1).
--   * The g.f. of the offset-1 sequence is Sum_{n >= 1} a(n) x^n, written as `PowerSeries.mk` of the
--     function that is 0 at n = 0 and a(n) for n ≥ 1; the identity is stated over ℤ⟦X⟧,
--     cross-multiplied by the denominator (x-1)*(x+1)*(2*x-1)*(2*x+1), whose constant coefficient is 1.
-- source:
--   https://oeis.org/A213243

import Mathlib
import Definitions.hex_30.hex_49.Def_Sublemma_Rem_oeis_a213243

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a213243 :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (-1) * ((-2 + (-1) ^ n) * (-1 + 2 ^ n)) / 3) ∧
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 5 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) *
        ((X - 1) * (X + 1) * (2 * X - 1) * (2 * X + 1) : PowerSeries ℤ) =
      X * (2 * X ^ 2 + X + 1) := by sorry
end Sublemma.OEIS
