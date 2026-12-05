-- Prove2me | Theorems.hex_a1.hex_54.Thm_Helfgott_numerics_M_book
-- name    : Helfgott.numerics_M_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T08:57:39.043913+00:00
-- url     : https://prove2.me/theorems/a1540e5b-9e7c-5f60-860e-52c5c1aca0cd
-- title:
--   Numerical core of the repaired minor-arc bound (book normalisation)
-- statement:
--   ## The numerical core of the repaired minor-arc bound (book normalisation)
--
--   This is the top-level numerical statement of the external ternary-Goldbach formalisation
--   (calr3/ternary-goldbach, `MinorArcs/NumericsFinal.lean: numerics_M`). It asserts that for
--   every $x \ge 4.9\cdot 10^{26}$ there is an $r_2$ satisfying the finite range conditions and
--   $$\mathrm{Mexpr}(x,r_2)\le 1.007,$$
--   the numerical inequality feeding the repaired Theorem 13.2.1 (Z1 structure bound).
--
--   The external proof is a finite cell decomposition: `cell0`–`cell8` (generated in
--   `NumericsCells.lean`, 346 KB) cover $x\in[4.9\cdot10^{26},4.9\cdot10^{101}]$ and `asymp_goal`
--   (`NumericsAsymp.lean`) covers $x\ge 4.9\cdot10^{101}$. Each cell is closed by `norm_num`
--   together with explicit Taylor bounds on `Real.log`; these certificates are the ~2340
--   RSBounds/MoebiusCert modules of the external library. All definitions used here
--   (`sig`, `Dx`, `cL`, `Mexpr`, `ghatY`, `gx`, `hfun`, `Fr`, `Lg`, `R`, `κ`, `cE`) are bundled
--   in `Definitions.Def_Helfgott_NumericsCore` and use only Mathlib's real-analysis API.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsFinal.lean (numerics_M), NumericsCells.lean (cell0-cell8), NumericsAsymp.lean (asymp_goal).

import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib

namespace Helfgott

theorem numerics_M_book (x : ℝ) (hx : (49 : ℝ)*10^25 ≤ x) :
    NumericsGoal x := by sorry

end Helfgott
