-- Prove2me | Theorems.hex_5b.hex_25.Thm_Helfgott_prop_7_1_5_of_inputs_book
-- name    : Helfgott.prop_7_1_5_of_inputs_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:03:48.167089+00:00
-- url     : https://prove2.me/theorems/5b253588-7390-5488-8091-c628d587de61
-- title:
--   Proposition 7.1.5 from the explicit Mellin sum and integral closed form
-- statement:
--   ## Assembly of Proposition 7.1.5
--
--   Assume the explicit Mellin-sum estimate of Proposition 9.5.1 and the closed form
--   of the logarithmic $\eta_+$ integral. Then there exists $E_2$ with
--
--   $$
--   |E_2| \le 2\cdot 10^{-6} + \frac{366.91}{\sqrt{x}}
--   $$
--
--   such that
--
--   $$
--   \sum_{n\ge1}\Lambda(n)\log n\,\eta_+(n/x)^2
--    = 0.640206\,x\log x - 0.021095\,x + E_2\,x\log x .
--   $$
--
--   The proof is pure assembly: write $S-xI$ for the Mellin error, bound
--   $x\,(I-(0.640206\log x-0.021095))$ by the integral closed form, add the two errors,
--   and divide by $x\log x>0$.
-- source:
--   calr3/ternary-goldbach MajorArcs/Prop715.lean (prop_7_1_5').

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib
open Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators Classical

namespace Helfgott

theorem prop_7_1_5_of_inputs_book {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (h1 : |(∑' n : ℕ, vonMangoldt n * Real.log n * etaPlus ((n : ℝ) / x) ^ 2) -
        x * ∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)| ≤
      1e-8 * (x * Real.log x))
    (h2 : |(∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7) :
    ∃ E₂ : ℝ, |E₂| ≤ 2e-6 + 366.91 / √x ∧
      ∑' n : ℕ, vonMangoldt n * Real.log n * etaPlus ((n : ℝ) / x) ^ 2 =
        0.640206 * x * Real.log x - 0.021095 * x + E₂ * x * Real.log x := by sorry

end Helfgott
