-- Prove2me | Theorems.hex_63.hex_9b.Thm_Sublemma_OEIS_oeis_a195236
-- name    : Sublemma.OEIS.oeis_a195236
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:13.351901+00:00
-- url     : https://prove2.me/theorems/639b8243-65ee-5d96-81bc-a2d4d0f3ac0e
-- title:
--   A195236: Number of lower triangles of a 6 X 6 0..n array with each element differing from all of its diagonal, vertic...
-- statement:
--   # A195236: Number of lower triangles of a 6 X 6 0..n array with each element differing from all of its diagonal, vertical, antidiagonal and horizontal neighbors by one or less.
--
--   Source: https://oeis.org/A195236
--   Credit: @ivillar
--
--   Status: open conjecture (Colin Barker, May 06 2018). The entry records, as conjectures:
--   * G.f.: x*(2097152 + 6127761*x + 2182632*x^2 + 237516*x^3 + 9546*x^4) / (1 - x)^2.
--   * a(n) = 2*a(n-1) - a(n-2) for n>5.
--   This file formalizes the second one, the recurrence, for every n > 5 exactly as stated.
--   (Robert Israel remarks in A195232, Nov 21 2017, that the entries of a solution differ by a
--   bounded amount, so the first differences are eventually constant; the recurrence on the full
--   range n > 5 is the claim made here.)
--
--   Formalization notes:
--   * Offset 1, as in the entry (data: 2097152, 10322065, 20729610, 31374671, ...).
--   * The lower triangle of a 6 X 6 array is made of the cells `(i, j)` with column `j ≤` row `i`
--     (`i, j ∈ {0, 1, ..., 5}`, row 0 on top, column 0 on the left), main diagonal included: its rows
--     have 1, 2, ..., 6 cells, as in the examples of the entry (21 cells in all; a(1) = 2^21). An
--     array is a map `f : Cell → Fin (n + 1)`, i.e. an entry in 0..n for each cell. Arrays are
--     labelled: they are not identified up to symmetry.
--   * The diagonal, vertical, antidiagonal and horizontal neighbors of a cell are the other cells of
--     the triangle whose row and column each differ from its own by at most 1 (the eight king
--     directions, `Adj`). "Differing by one or less" means `|f p - f q| ≤ 1`. This is the same
--     reading as in the statement of the sibling entry A195233 (row 3 of A195232).
--   * The recurrence is stated in `ℤ` for every n > 5, as in the entry.
-- source:
--   https://oeis.org/A195236

import Mathlib
import Definitions.hex_fd.hex_b0.Def_Sublemma_Rem_oeis_a195236

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a195236 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by sorry
end Sublemma.OEIS
