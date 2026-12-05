-- Prove2me | Theorems.hex_cf.hex_74.Thm_Helfgott_numerics_cell5_book
-- name    : Helfgott.numerics_cell5_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T08:58:37.636596+00:00
-- url     : https://prove2.me/theorems/cf749e20-80f7-5387-82f3-0592a0b1680d
-- title:
--   Numerical certificate cell 5 (book normalisation)
-- statement:
--   ## Numerical certificate cell 5 of the repaired minor-arc bound
--
--   The finite cell decomposition of `numerics_M` (calr3/ternary-goldbach, `MinorArcs/NumericsCells.lean`) covers $x$ in the interval $[49000000000000000000000000000000,\ 490000000000000000000000000000000000]$. In this range an explicit $r_2$ satisfies the range conditions and $\mathrm{Mexpr}(x,r_2)\le 1.007$. The external proof is a finite `norm_num` computation with explicit Taylor bounds on `Real.log`.
--
--   This node is one cell of the top-level statement `Helfgott.numerics_M_book`; the full claim follows by resolving all nine cells together with the asymptotic cell.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean: cell5.

import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib

namespace Helfgott

theorem numerics_cell5_book (x : ℝ) (hx1 : (49000000000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (490000000000000000000000000000000000 : ℝ)) :
    NumericsGoal x := by sorry

end Helfgott
