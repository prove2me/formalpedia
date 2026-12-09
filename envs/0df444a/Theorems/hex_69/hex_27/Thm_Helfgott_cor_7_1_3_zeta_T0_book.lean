-- Prove2me | Theorems.hex_69.hex_27.Thm_Helfgott_cor_7_1_3_zeta_T0_book
-- name    : Helfgott.cor_7_1_3_zeta_T0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T07:42:07.785018+00:00
-- url     : https://prove2.me/theorems/69273db9-cfdf-5447-abbd-b3ccfe227758
-- title:
--   Admissibility of $T_0=10^8$ for $|\delta|\le 1.2\cdot10^6$
-- statement:
--   If $|\delta|\le 1.2\cdot10^{6}$, then $\max\{10\pi|\delta|,\,50\}\le 10^{8}$; indeed $10\pi\cdot1.2\cdot10^6<4\cdot10^7<10^8$. Hence the threshold $T_0=10^8$ of [H, Cor 9.3.3] is admissible for the whole range of $\delta$ occurring in [H, Cor 7.1.3].
-- source:
--   Helfgott, *The ternary Goldbach conjecture* (book draft), Cor 7.1.3

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_zeta_T0_book {δ : ℝ} (hδ : |δ| ≤ (1200000 : ℝ)) :
    max (10 * π * |δ|) 50 ≤ (1e8 : ℝ) := by sorry

end Helfgott
