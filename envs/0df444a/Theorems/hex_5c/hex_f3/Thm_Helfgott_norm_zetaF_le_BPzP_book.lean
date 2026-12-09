-- Prove2me | Theorems.hex_5c.hex_f3.Thm_Helfgott_norm_zetaF_le_BPzP_book
-- name    : Helfgott.norm_zetaF_le_BPzP_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:44:45.532459+00:00
-- url     : https://prove2.me/theorems/5cf346e3-d0b4-5e29-9a2f-be0be83be40d
-- title:
--   Polynomial growth of $\zeta_F$ near the line $\Re s=2$
-- statement:
--   For every $w$ in the closed ball of radius $10$ about $2+iT$, $|\zeta_F(w)|\le B'_\zeta(T)=5.61\cdot10^5(|T|+22)^3(1.25(|T|+11))^9$.
-- source:
--   TernaryGoldbach.Explicit.ZetaPoly.norm_zetaF_le_BPzP

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace Helfgott

theorem norm_zetaF_le_BPzP_book {T : ℝ} {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) : ‖zetaF w‖ ≤ BPz T := by sorry

end Helfgott
