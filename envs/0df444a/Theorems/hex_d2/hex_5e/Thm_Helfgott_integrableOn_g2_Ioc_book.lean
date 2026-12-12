-- Prove2me | Theorems.hex_d2.hex_5e.Thm_Helfgott_integrableOn_g2_Ioc_book
-- name    : Helfgott.integrableOn_g2_Ioc_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:44:41.480208+00:00
-- url     : https://prove2.me/theorems/d25e18af-9512-5ad0-afc9-2dfdfc1f8fe1
-- title:
--   Helfgott.integrableOn_g2_Ioc_book
-- statement:
--   For $0\le b$, $g_2$ is integrable on $(a,b]$: it is measurable and bounded by $\lfloor b\rfloor^2$ there, since $g_2$ is the double sum of $\mu(r_1)\mu(r_2)/(\sigma(r_1)\sigma(r_2))\le1$ over $r_i\le t$.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num

open Real Finset MeasureTheory

namespace Helfgott

open TernaryGoldbach.MinorArcs

theorem integrableOn_g2_Ioc_book (a b : ℝ) (hb : 0 ≤ b) : IntegrableOn g2 (Set.Ioc a b) := by sorry
end Helfgott
