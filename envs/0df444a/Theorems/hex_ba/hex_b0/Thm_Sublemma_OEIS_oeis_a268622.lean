-- Prove2me | Theorems.hex_ba.hex_b0.Thm_Sublemma_OEIS_oeis_a268622
-- name    : Sublemma.OEIS.oeis_a268622
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:59.881304+00:00
-- url     : https://prove2.me/theorems/bab02b1d-381e-558a-96b2-41621b39dc84
-- title:
--   A268622: Number of n X 2 0..2 arrays with some element plus some horizontally or vertically adjacent neighbor totalli...
-- statement:
--   # A268622: Number of n X 2 0..2 arrays with some element plus some horizontally or vertically adjacent neighbor totalling two no more than once
--
--   Source: https://oeis.org/A268622
--
--   OEIS Foundation and contributors, CC BY-SA 4.0.
--   Offset 1 (data 9, 42, 174, 666, 2430, ...).
--
--   Conventions:
--   * An n X 2 array is `x : Fin n → Fin 2 → Fin 3`: row `i`, column `j`, entry `x i j` in `0..2`.
--   * Horizontally adjacent pairs: the two entries `x i 0` and `x i 1` of each row `i`.
--   * Vertically adjacent pairs: the entries `x i j` and `x (i + 1) j` for each column `j`.
--     For an array with `m + 1` rows these are indexed by `(i, j) : Fin m × Fin 2`
--     (rows `i.castSucc` and `i.succ`).
--   * Totalling two no more than once: at most one unordered pair of adjacent entries sums to 2.
--     (A direct count with this reading reproduces the listed data.)
--   * `a 0 = 0` is a convention outside the offset; it does not change the generating function
--     identity, whose series has zero constant term.
--
--   Conjectures (empirical recurrence in the formula section, and Colin Barker, Mar 21 2018):
--   a(n) = 6*a(n-1) - 9*a(n-2) for n>3; G.f.: 3*x*(3 - x)*(1 - x) / (1 - 3*x)^2;
--   a(n) = 2*3^(n-2)*(5+8*n) for n>1.
--   The generating function is stated after multiplication by its denominator, whose constant
--   term is one. The closed form has negative exponents at small `n`, so it is stated in `ℚ`
--   with integer exponents.
-- source:
--   https://oeis.org/A268622

import Mathlib
import Definitions.hex_8e.hex_19.Def_Sublemma_Rem_oeis_a268622

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a268622 :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * a (n - 1) - 9 * a (n - 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X) ^ 2 =
      3 * X * (3 - X) * (1 - X)) ∧
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 2 * 3 ^ ((n : ℤ) - 2) * (5 + 8 * n)) := by sorry
end Sublemma.OEIS
