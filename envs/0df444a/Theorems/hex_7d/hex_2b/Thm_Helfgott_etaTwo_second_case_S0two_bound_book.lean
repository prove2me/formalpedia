-- Prove2me | Theorems.hex_7d.hex_2b.Thm_Helfgott_etaTwo_second_case_S0two_bound_book
-- name    : Helfgott.etaTwo_second_case_S0two_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T05:17:43.323628+00:00
-- url     : https://prove2.me/theorems/7d2b5ca0-5df3-5422-9d87-fa90675a4b81
-- title:
--   Crude bound |S_{0,2}| ≤ 3 log x
-- statement:
--   [H, §6.1]: the even part $S_{0,2}$ is trivially bounded,
--   $$\left|S_{0,2}(\alpha,x)\right|\le 3\log x \qquad (x\ge 1),$$
--   since $\eta_2\le 3$ and $\Lambda$ is supported on prime powers, so that only $n=2^k\le x$ contribute and $\sum_{2^k\le x}\log 2\le\log x$. This is the crude `norm_S0two_le`.
-- source:
--   MinorArcs/Assembly.lean (norm_S0two_le)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_S0two_bound_book (α : AddCircle (1 : ℝ)) (x : ℝ)
    (hx : 1 ≤ x) :
    ‖S0two α x‖ ≤ 3 * Real.log x := by sorry

end Helfgott
