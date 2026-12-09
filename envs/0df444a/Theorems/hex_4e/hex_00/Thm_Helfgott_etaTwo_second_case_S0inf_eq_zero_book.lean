-- Prove2me | Theorems.hex_4e.hex_00.Thm_Helfgott_etaTwo_second_case_S0inf_eq_zero_book
-- name    : Helfgott.etaTwo_second_case_S0inf_eq_zero_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T05:17:48.320633+00:00
-- url     : https://prove2.me/theorems/4e00a3e0-89b1-5eeb-a019-ba3872e9d52b
-- title:
--   S_{0,∞} vanishes for V ≤ x/4
-- statement:
--   [H, §6.1]: the tail $S_{0,\infty}$ vanishes for $V\le x/4$. Because $\eta_2(t)=0$ for $t<1/2$ and every odd $n\le V$ has $n/x<1/2$ under that hypothesis, all summands of $S_{0,\infty}(\alpha,x,V)=\sum_{n\le V,\ n\text{ odd}}\Lambda(n)e(\alpha n)\eta_2(n/x)$ vanish.
-- source:
--   MinorArcs/Decomposition.lean (S0inf_eq_zero)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_S0inf_eq_zero_book (α : AddCircle (1 : ℝ)) (x : ℝ) (V : ℕ)
    (hx : 0 < x) (hV : (V : ℝ) ≤ x / 4) :
    S0inf α x V = 0 := by sorry

end Helfgott
