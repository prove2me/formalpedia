-- Prove2me | Theorems.hex_66.hex_5e.Thm_Helfgott_abs_T2_sub_le_book
-- name    : Helfgott.abs_T2_sub_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:44:18.416613+00:00
-- url     : https://prove2.me/theorems/665eb2b3-26a8-5490-b59b-05c57b6fd63f
-- title:
--   Helfgott.abs_T2_sub_le_book
-- statement:
--   For $S\ge1$, $\bigl|T_2(S)-\tfrac14\int_1^S g_2(y)\,dy/y\bigr|\le S^{-1}\int_1^S|g_2(y)|\,dy$. This is the Abel-summation comparison of the discrete sum $T_2$ with the integral, proved from $\int_{(0,1]}g_2N_S=0$ and the bound $|N_S(y)-y|\le1$ for the counting function $N_S$.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num

open Real Finset MeasureTheory

namespace Helfgott

open TernaryGoldbach.MinorArcs

theorem abs_T2_sub_le_book {S : ℝ} (hS : 1 ≤ S) :
    |T2 S - 1 / 4 * (∫ y in (1 : ℝ)..S, g2 y / y)| ≤ S⁻¹ * ∫ y in (1 : ℝ)..S, |g2 y| := by sorry
end Helfgott
