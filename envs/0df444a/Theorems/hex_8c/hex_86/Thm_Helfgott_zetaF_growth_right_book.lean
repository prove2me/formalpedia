-- Prove2me | Theorems.hex_8c.hex_86.Thm_Helfgott_zetaF_growth_right_book
-- name    : Helfgott.zetaF_growth_right_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:50:33.785177+00:00
-- url     : https://prove2.me/theorems/8c86698c-f70d-5a50-a50d-67841e0e1548
-- title:
--   Growth of $(s-1)\zeta(s)$ on $\Re s>0$ via Abel summation
-- statement:
--   For $\Re s>0$, $|\zeta_F(s)|\le|s|+|s||s-1|/\Re s$, obtained from Abel summation with the sawtooth $\lfloor t\rfloor-t$: $\zeta(s)=s/(s-1)+s\int_1^\infty(\lfloor t\rfloor-t)t^{-s-1}dt$, differentiating the integral under the integral sign and bounding $\lfloor t\rfloor-t$ by $1$.
-- source:
--   TernaryGoldbach.Explicit.ZetaGrowth.norm_zetaF_le

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real

namespace Helfgott

theorem zetaF_growth_right_book {s : ℂ} (hs : 0 < s.re) :
    ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by sorry

end Helfgott
