-- Prove2me | Theorems.hex_c9.hex_24.Thm_Helfgott_err933New_le_book
-- name    : Helfgott.err933New_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T07:08:00.780294+00:00
-- url     : https://prove2.me/theorems/c92435dd-c77a-535f-a39e-b774315a3f9c
-- title:
--   `err933New` at `T₀ = 10⁸/q` is `≤ 10⁻¹⁷ + 4.7·10⁶/(√q √y)`
-- statement:
--   ## Numerical evaluation of the `q ≥ 2` error at $T_0=10^8/q$
--
--   For $y\ge10^{25}$, $2\le q\le 3\cdot10^5$ and $|\delta|\le 4\cdot3\cdot10^5/q$,
--   $\mathrm{err933New}(q,10^8/q,\delta,y)\le 10^{-17}+4.7\cdot10^{6}/(\sqrt{q}\sqrt{y})$.
--
--   The proof bounds the four pieces separately: $1.37259E_{1,b}\le 4.7\cdot10^6/\sqrt{q}$ (from $Z_L\le145.21$ at $T_0=10^8/q$),
--   $1.92182E_{0,b}\le10^{-20}y$ (from $E_{0,b}\le15300$ and $y\ge10^{25}$), $E_{2,b}\le$ exponential decay $\ll y^{-1}$, and
--   $2.74517V_b/(2\pi y\sqrt{y})\le10^{-20}$ (from $V_b\le10^{17}$ at $|\delta|\le1.2\cdot10^6$, $\sqrt{y}\ge3.16\cdot10^{12}$).
--   Purely numerical: elementary $
--   \log$/$
--   \exp$ estimates and `norm_num`; no analytic input.
--
--   Port of `err933New_le` (`MajorArcs/Cor713.lean:567`) together with its auxiliaries `ZL_le`, `Z3_le`, `E1b_le`, `E2b_le`, `E0b_le`, `Vb_le`.
-- source:
--   calr3/ternary-goldbach MajorArcs/Cor713.lean (err933New_le, ZL_le, Z3_le, E1b_le, E2b_le, E0b_le, Vb_le)

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem err933New_le_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    err933New q (1e8 / q) δ y ≤ 1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y := by sorry

end Helfgott
