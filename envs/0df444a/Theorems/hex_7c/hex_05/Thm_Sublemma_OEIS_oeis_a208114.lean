-- Prove2me | Theorems.hex_7c.hex_05.Thm_Sublemma_OEIS_oeis_a208114
-- name    : Sublemma.OEIS.oeis_a208114
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:23.468428+00:00
-- url     : https://prove2.me/theorems/7c05e27b-5f3d-56a8-a77c-185d728d4b9e
-- title:
--   A208114: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.
-- statement:
--   # A208114: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 1 vertically.
--
--   Source: https://oeis.org/A208114
--   Credit: @clementtrecourt
--
--   The conjectures listed in the entry, all stated below as one conjunction:
--   * G.f.: x*(9 + 63*x + 45*x^2 + 67*x^3 + 11*x^4 - 3*x^5 - x^6 + x^7) / ((1 - x)^5*(1 + x)^3).
--   * a(n) = n^4 + 4*n^3 + 6*n^2 + 4*n + 1 for n even.
--   * a(n) = n^4 + 4*n^3 + 4*n^2 for n odd.
--
--   Conventions: patterns are read left to right along rows and top to bottom along columns (this reading reproduces the OEIS data).
--   Offset 1: a(n) is the number of arrays with n rows and 4 columns, entries in 0..1, in which no three consecutive entries of a row (left to right) form 0 0 0 or 0 1 0 and no three consecutive entries of a column (top to bottom) form 0 0 1 or 0 1 1.
--   An independent transfer-matrix count reproduces the first 25 listed terms, and each formula was checked against every listed term (n up to 33).
-- source:
--   https://oeis.org/A208114

import Mathlib
import Definitions.hex_01.hex_cf.Def_Sublemma_Rem_oeis_a208114

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a208114 :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 5 * (1 + X) ^ 3 : PowerSeries ℚ) = X * (9 + 63 * X + 45 * X ^ 2 + 67 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7)) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → (a n : ℚ) = (n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 1) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → (a n : ℚ) = (n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 4 * (n : ℚ) ^ 2) := by sorry
end Sublemma.OEIS
