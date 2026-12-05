-- Prove2me | Theorems.hex_5f.hex_60.Thm_Helfgott_etaPlus_sq_log_main_coeffs_of_decomp_book
-- name    : Helfgott.etaPlus_sq_log_main_coeffs_of_decomp_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-05T11:19:19.399955+00:00
-- url     : https://prove2.me/theorems/5f600417-f1a5-56cb-8a99-be4cf4610cf4
-- title:
--   Main coefficient bounds for a given six-piece decomposition
-- statement:
--   ## Main coefficients of a six-piece decomposition
--
--   For any decomposition $h$ of the logarithmic $\eta_+$ integral into six coefficients
--   $A,B,C_0,C_1,Q_0,Q_1$, the canonically selected pair $A,B$ satisfies
--   $A\in[0.640205997,0.640205998]$ and $B\in[-0.02109479,-0.02109477]$.
--   These are the explicit polynomial quadratures of [H, (9.94)].
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (etaO_numerics).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_main_coeffs_of_decomp_book {x : ℝ}
    (h : ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1) :
    0.640205997 ≤ Classical.choose (h) ∧ Classical.choose (h) ≤ 0.640205998 ∧
    -0.02109479 ≤ Classical.choose (Classical.choose_spec (h)) ∧ Classical.choose (Classical.choose_spec (h)) ≤ -0.02109477 := by sorry

end Helfgott
