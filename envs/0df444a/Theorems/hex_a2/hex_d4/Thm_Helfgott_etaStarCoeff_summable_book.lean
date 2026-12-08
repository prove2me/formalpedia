-- Prove2me | Theorems.hex_a2.hex_d4.Thm_Helfgott_etaStarCoeff_summable_book
-- name    : Helfgott.etaStarCoeff_summable_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T02:32:41.309938+00:00
-- url     : https://prove2.me/theorems/a2d41621-057b-5166-a385-08aa22a0b736
-- title:
--   Absolute summability of the eta-star coefficients
-- statement:
--   For every real x > 0, the series over n >= 1 of Lambda(n) times the absolute value of etaStar(n/x) is summable. Here Lambda is the von Mangoldt function and etaStar is the doubled smoothed minor-arc weight (Mellin convolution of etaTwo with phi at argument 49 t). This is the quantitative ingredient used to bound the eta-star exponential sum uniformly.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LinftyLevels.lean: the analysis of S_{eta_*} via the Mellin window of etaStar

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem etaStarCoeff_summable_book {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * ‖etaStar ((n : ℝ) / x)‖) := by sorry

end Helfgott
