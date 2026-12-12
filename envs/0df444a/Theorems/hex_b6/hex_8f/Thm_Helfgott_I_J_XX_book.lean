-- Prove2me | Theorems.hex_b6.hex_8f.Thm_Helfgott_I_J_XX_book
-- name    : Helfgott.I_J_XX_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:44:52.400137+00:00
-- url     : https://prove2.me/theorems/b68fb069-37b0-5428-9a71-31422071c44d
-- title:
--   Helfgott.I_J_XX_book
-- statement:
--   Kernel-checked rational bound for the two integrals over $(1,10^4]$: with $D=10^{30}$, $D^2\int_1^{10^4} g_2/y\le I_{\mathrm{fin}}+10^{17}D$ and $D^2\int_1^{10^4}|g_2|\le J_{\mathrm{fin}}+10^{17}D$. Since $g_2$ is constant on each interval $(j,j+1]$ with value $g_2(j)$, both integrals are finite sums over $j\le10^4$ of $g_2(j)\log((j+1)/j)$ and $|g_2(j)|/\max(j,1)$; the error $10^{17}D$ absorbs the rounding of $\log$.

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs
import Definitions.hex_ba.hex_c5.Def_V2T42_T2Num

open Real Finset MeasureTheory

namespace Helfgott

open TernaryGoldbach.MinorArcs

theorem I_J_XX_book : (D : ℝ) ^ 2 * ∫ y in (1 : ℝ)..10000, g2 y / y ≤ Ifin + 10 ^ 17 * D ∧
    (D : ℝ) ^ 2 * ∫ y in (1 : ℝ)..10000, |g2 y| ≤ Jfin + 10 ^ 17 * D := by sorry
end Helfgott
