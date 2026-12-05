-- Prove2me | Theorems.hex_96.hex_0f.Thm_Helfgott_prop_9_5_1_book
-- name    : Helfgott.prop_9_5_1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:03:47.7838+00:00
-- url     : https://prove2.me/theorems/960fb684-9acb-5b1a-8fea-d5a08cff7fa9
-- title:
--   Explicit von Mangoldt Mellin sum with GRH error (book normalisation)
-- statement:
--   ## Explicit Mellin sum for the von Mangoldt log-weighted smoothing
--
--   Let $x \ge 4.9\cdot 10^{26}$ and let $\eta_+$ be the book-normalised smooth major-arc weight.
--   Then
--
--   $$
--   \left|\sum_{n\ge 1}\Lambda(n)\,\log n\,\eta_+(n/x)^2
--    \;-\; x\int_0^\infty \eta_+(t)^2\log(xt)\,dt\right|
--    \;\le\; 10^{-8}\,x\log x .
--   $$
--
--   This is [H, Prop 9.5.1]: the explicit formula for the principal Dirichlet character at conductor
--   $1$, combined with Platt's numerical verification of GRH up to height $500$. The error is
--   absolute and uniform in this range of $x$. Together with the closed form of the integral
--   it yields Proposition 7.1.5.
-- source:
--   calr3/ternary-goldbach MajorArcs/Prop715.lean (prop_9_5_1).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib
open Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators Classical

namespace Helfgott

theorem prop_9_5_1_book {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) :
    |(∑' n : ℕ, vonMangoldt n * Real.log n * etaPlus ((n : ℝ) / x) ^ 2) -
        x * ∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)| ≤
      1e-8 * (x * Real.log x) := by sorry

end Helfgott
