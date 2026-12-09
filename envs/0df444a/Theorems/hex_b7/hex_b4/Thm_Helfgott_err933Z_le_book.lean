-- Prove2me | Theorems.hex_b7.hex_b4.Thm_Helfgott_err933Z_le_book
-- name    : Helfgott.err933Z_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T07:42:04.447677+00:00
-- url     : https://prove2.me/theorems/b7b47082-fa9e-51fa-9d8a-22818fca89ea
-- title:
--   The ζ error term at $T_0=10^8$ is at most $10^{-17}+4.7\cdot10^6/\sqrt{y}$
-- statement:
--   For $y\ge 10^{25}$ and real $\delta$ with $|\delta|\le 1.2\cdot10^6$, $$\mathrm{err}^{\zeta}_{9.3.3}(10^8,\delta,y)\;\le\;10^{-17}+\frac{4.7\cdot10^6}{\sqrt{y}}.$$
--
--   The three summands are bounded separately: $E_2$ is below $2\cdot10^{-18}$ because the tail is governed by $100\le y/(\pi|\delta|)$ and $\rho_B,\rho_A\le e^{-0.615}$, the $E_1/\sqrt{y}$ term is at most $4.7\cdot10^6/\sqrt{y}$ using $Z_L\le 136.1$ and the Plancherel square-root bounds, and the remaining $1/y$ and $1/(y\sqrt y)$ terms are far below $10^{-17}$ since $112 Z_3(0)\le 15300$ and $V_\zeta\le 10^{17}$.
-- source:
--   Helfgott, *The ternary Goldbach conjecture* (book draft), Cor 7.1.3; MajorArcs/Cor713.lean (err933Z_le)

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

theorem err933Z_le_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {δ : ℝ} (hδ : |δ| ≤ (1200000 : ℝ)) :
    err933Z (1e8 : ℝ) δ y ≤ 1e-17 + 4.7e6 / Real.sqrt y := by sorry

end Helfgott
