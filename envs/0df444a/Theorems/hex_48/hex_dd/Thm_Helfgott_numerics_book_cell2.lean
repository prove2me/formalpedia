-- Prove2me | Theorems.hex_48.hex_dd.Thm_Helfgott_numerics_book_cell2
-- name    : Helfgott.numerics_book_cell2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T12:46:32.306502+00:00
-- url     : https://prove2.me/theorems/48dd15dc-4cdf-5472-99bb-96cbbfc7cbf7
-- title:
--   Book-level numerical certificate, cell 2
-- statement:
--   ## Numerical certificate for the book-level functional
--
--   On this interval, the assembly functional with the book-normalisation closed forms (`Mexprbook`, literal Euler constant) admits an admissible truncation level `r₂` with `Mexprbook x r₂ ≤ 1.007`. The witness is the fixed sample point of the external certificate, and the verification is the same interval arithmetic as the repository cells of `NumericsCells.lean`, with the upper bound `exp γ ≤ 1.7882` replaced by the direct numerical bound for the literal constant.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean, cell2 (book normalisation).

import Definitions.hex_a1.hex_c5.Def_Helfgott_NumericsGoalBook
import Mathlib

namespace Helfgott

theorem numerics_book_cell2 (x : ℝ) (hx1 : (4900000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (49000000000000000000000000000 : ℝ)) :
    NumericsGoalBook x := by sorry

end Helfgott
