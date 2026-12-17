-- Prove2me | Theorems.hex_87.hex_91.Thm_Sublemma_OEIS_oeis_a195233
-- name    : Sublemma.OEIS.oeis_a195233
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:02.345484+00:00
-- url     : https://prove2.me/theorems/87919743-a42c-53ea-9e96-7dbd21e38169
-- title:
--   A195233: Number of lower triangles of a 3 X 3 0..n array with each element differing from all of its diagonal, vertic...
-- statement:
--   # A195233: Number of lower triangles of a 3 X 3 0..n array with each element differing from all of its diagonal, vertical, antidiagonal and horizontal neighbors by one or less.
--
--   Source: https://oeis.org/A195233
--   Credit: @Salofe
--
--   Conjectures from Colin Barker, May 06 2018, quoted verbatim from the entry:
--   * "G.f.: x*(64 + 27*x) / (1 - x)^2."
--   * "a(n) = 2*a(n-1) - a(n-2) for n>2."
--
--   Formalization notes:
--   * Offset 1, as in the entry (data: 64, 155, 246, 337, 428, ...). The value `a 0` (entries in
--     0..0) is never used.
--   * The lower triangle of a 3 X 3 array is made of the cells `(i, j)` with column `j ≤` row `i`
--     (`i, j ∈ {0, 1, 2}`, row 0 on top, column 0 on the left), main diagonal included: its rows
--     have 1, 2, 3 cells, as in the examples of the entry. An array is a map
--     `f : Cell → Fin (n + 1)`, i.e. an entry in 0..n for each of the 6 cells. Arrays are labelled:
--     they are not identified up to symmetry.
--   * The diagonal, vertical, antidiagonal and horizontal neighbors of a cell are the other cells of
--     the triangle whose row and column each differ from its own by at most 1 (the eight king
--     directions, `Adj`). "Differing by one or less" means `|f p - f q| ≤ 1`.
--   * This reading reproduces the data: exhaustive enumeration of all arrays gives 64, 155, 246,
--     337, 428 for n = 1, ..., 5 (and the listed terms up to n = 12), and the 11 solutions shown in
--     the entry for n = 4 satisfy it. With horizontal and vertical neighbors only one would get 64,
--     217, 386 for n = 1, 2, 3. Counting instead the lower triangles of the valid full 3 X 3 arrays
--     gives the same numbers: a valid triangle extends to a valid full array by giving the three cells
--     above the diagonal the value of the center cell.
--   * The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power series
--     over `ℚ` with the denominator `(1 - x)^2` cleared (it has constant coefficient 1, so it is
--     invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
--   * The recurrence is stated in `ℤ` for every n > 2, as in the entry.
-- source:
--   https://oeis.org/A195233

import Mathlib
import Definitions.hex_da.hex_9a.Def_Sublemma_Rem_oeis_a195233

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a195233 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 2 =
        X * (64 + 27 * X) ∧
    ∀ n : ℕ, 2 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by sorry
end Sublemma.OEIS
