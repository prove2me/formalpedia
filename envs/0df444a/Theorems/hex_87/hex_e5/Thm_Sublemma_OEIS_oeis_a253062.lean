-- Prove2me | Theorems.hex_87.hex_e5.Thm_Sublemma_OEIS_oeis_a253062
-- name    : Sublemma.OEIS.oeis_a253062
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:57.059387+00:00
-- url     : https://prove2.me/theorems/87e507e3-c081-5ee5-be51-a657ac837e87
-- title:
--   A253062: Barker's recurrence and generating function
-- statement:
--   # A253062: Barker's recurrence and generating function
--
--   Source: https://oeis.org/A253062
--   Credit: @ivillar
--
--   Status: open conjecture (Colin Barker, Feb 21 2015).
--
--   A253062 (offset 1): largest order of a rooted tree that does not contain a rooted caterpillar subtree of
--   order n; data 0, 1, 2, 3, 5, 7, 11, 16, 23, 34, 49, 70, 103, 148, 211, 310, 445, 634, 931, 1336, ...
--   (reference: S. Brandt, J. Müttel and D. Rautenbach, The circumference of the square of a connected graph,
--   Combinatorica 34 (2014)).
--
--   Conjectures (Colin Barker, Feb 21 2015):
--   a(n) = a(n-1)+3*a(n-3)-3*a(n-4) for n>10.
--   G.f.: -x^2*(x^8-x^7+x^6-x^5+x^4+x^3-x^2-x-1) / ((x-1)*(3*x^3-1)).
--
--   Formalization: the formula section of the entry says See Maple code, and the Maple program of the entry
--   computes the terms as follows, which is used as the definition here: a(1..9) = 0, 1, 2, 3, 5, 7, 11, 16, 23,
--   and for n >= 10, a(n) = f(r-2, s), where s = n mod 3, replaced by 3 when it is 0, r = (n-s)/3, and
--   f(k,1) = (23*3^k-1)/2, f(k,2) = (33*3^k-1)/2, f(k,3) = (47*3^k-1)/2 (these numbers are odd before the
--   halving, so the division in ℕ is exact). a(0) = 0 is a convention, so that the power series with
--   coefficients a(n), n >= 0, is the generating function Sum_{n>=1} a(n) x^n.
--   `main` has two parts: the recurrence for n >= 11 (all indices are terms there), and the generating
--   function, stated multiplied by its denominator, as an identity of formal power series over ℤ.
-- source:
--   https://oeis.org/A253062

import Mathlib
import Definitions.hex_7c.hex_d2.Def_Sublemma_Rem_oeis_a253062

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a253062 :
    (∀ n : ℕ, 11 ≤ n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)) := by sorry
end Sublemma.OEIS
