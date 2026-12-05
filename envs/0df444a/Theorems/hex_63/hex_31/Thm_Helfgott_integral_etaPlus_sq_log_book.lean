-- Prove2me | Theorems.hex_63.hex_31.Thm_Helfgott_integral_etaPlus_sq_log_book
-- name    : Helfgott.integral_etaPlus_sq_log_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:03:48.049476+00:00
-- url     : https://prove2.me/theorems/6331345a-5759-5c9c-ab50-ab6ed9935cde
-- title:
--   Closed form of the eta-plus squared log integral (book normalisation)
-- statement:
--   ## Closed form of the logarithmic eta-plus integral
--
--   For $x \ge 1$,
--
--   $$
--   \left|\int_0^\infty \eta_+(t)^2\log(xt)\,dt
--    -\bigl(0.640206\,\log x - 0.021095\bigr)\right|
--    \le 1.95\cdot 10^{-6}\log x + 5.3\cdot 10^{-7}.
--   $$
--
--   This is [H, (9.94)], proved by an explicit numerical quadrature of the band-limited kernel
--   representation of $\eta_+$. It supplies the main term $0.640206\,x\log x$ and the linear term
--   $-0.021095\,x$ of Proposition 7.1.5.
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (integral_etaPlus_sq_log).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib
open Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators Classical

namespace Helfgott

theorem integral_etaPlus_sq_log_book {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    |(∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by sorry

end Helfgott
