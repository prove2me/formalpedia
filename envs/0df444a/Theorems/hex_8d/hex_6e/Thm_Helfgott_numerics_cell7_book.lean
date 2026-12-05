-- Prove2me | Theorems.hex_8d.hex_6e.Thm_Helfgott_numerics_cell7_book
-- name    : Helfgott.numerics_cell7_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T08:58:41.073333+00:00
-- url     : https://prove2.me/theorems/8d6e6822-7be3-508e-bd99-715057bb2d53
-- title:
--   Numerical certificate cell 7 (book normalisation)
-- statement:
--   ## Numerical certificate cell 7 of the repaired minor-arc bound
--
--   The finite cell decomposition of `numerics_M` (calr3/ternary-goldbach, `MinorArcs/NumericsCells.lean`) covers $x$ in the interval $[49000000000000000000000000000000000000000000,\ 490000000000000000000000000000000000000000000000000000000000]$. In this range an explicit $r_2$ satisfies the range conditions and $\mathrm{Mexpr}(x,r_2)\le 1.007$. The external proof is a finite `norm_num` computation with explicit Taylor bounds on `Real.log`.
--
--   This node is one cell of the top-level statement `Helfgott.numerics_M_book`; the full claim follows by resolving all nine cells together with the asymptotic cell.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean: cell7.

import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib

namespace Helfgott

theorem numerics_cell7_book (x : ℝ) (hx1 : (49000000000000000000000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (490000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    NumericsGoal x := by sorry

end Helfgott
