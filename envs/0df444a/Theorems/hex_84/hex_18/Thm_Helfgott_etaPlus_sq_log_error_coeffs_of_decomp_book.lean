-- Prove2me | Theorems.hex_84.hex_18.Thm_Helfgott_etaPlus_sq_log_error_coeffs_of_decomp_book
-- name    : Helfgott.etaPlus_sq_log_error_coeffs_of_decomp_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-05T11:19:19.823432+00:00
-- url     : https://prove2.me/theorems/841846e2-9b05-5f55-b7d3-1562c90a4f39
-- title:
--   Error coefficient bounds for a given six-piece decomposition
-- statement:
--   ## Error coefficients of a six-piece decomposition
--
--   For any decomposition $h$ of the logarithmic $\eta_+$ integral, the canonical cross-term
--   and tail coefficients satisfy $|C_0|\le3.793125\cdot10^{-7}$,
--   $|C_1|\le9.2875\cdot10^{-8}$, $0\le Q_0\le2.3\cdot10^{-7}$ and
--   $|Q_1|\le8.51\cdot10^{-8}$.
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (abs_integral_Dg_mul_le, integral_Dg_sq_le).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_error_coeffs_of_decomp_book {x : ℝ}
    (h : ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1) :
    |Classical.choose (Classical.choose_spec (Classical.choose_spec (h)))| ≤ (6069 : ℝ) / 16000000000 ∧
    |Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))| ≤ (743 : ℝ) / 8000000000 ∧
    0 ≤ Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))) ∧ Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))) ≤ (23 : ℝ) / 200000000 ∧
    |Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))))| ≤ (851 : ℝ) / 10000000000 := by sorry

end Helfgott
