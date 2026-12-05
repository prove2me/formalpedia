-- Prove2me | Theorems.hex_7c.hex_2e.Thm_Helfgott_etaPlus_sq_log_six_pieces_book
-- name    : Helfgott.etaPlus_sq_log_six_pieces_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-05T11:12:29.529722+00:00
-- url     : https://prove2.me/theorems/7c2e33d1-7428-5a3b-92c3-c9cd210728a1
-- title:
--   Six-piece explicit decomposition of the eta-plus squared log integral (book normalisation)
-- statement:
--   ## Six-piece decomposition of the logarithmic eta-plus integral
--
--   For $x\ge 1$ there exist real numbers $A,B,C_0,C_1,Q_0,Q_1$ with
--
--   $$
--   \int_0^\infty \eta_+(t)^2\log(xt)\,dt
--    = (\log x)A + B + 2(\log x)C_0 + 2C_1 + (\log x)Q_0 + Q_1,
--   $$
--
--   where $A\in[0.640205997,0.640205998]$, $B\in[-0.02109479,-0.02109477]$,
--   $|C_0|\le 3.793125\cdot10^{-7}$, $|C_1|\le 9.2875\cdot10^{-8}$,
--   $0\le Q_0\le 2.3\cdot10^{-7}$ and $|Q_1|\le 8.51\cdot10^{-8}$.
--
--   This packages the band-limited change of variables $t=e^u$, the polynomial quadrature
--   of the main kernel, the Parseval cross-term bounds and the tail bound of [H, (9.94)].
--   It is the analytic input consumed by the closed-form estimate.
-- source:
--   calr3/ternary-goldbach MajorArcs/EtaPlusSqLog.lean (integral_etaPlus_sq_log_eq, etaO_numerics, abs_integral_Dg_mul_le, integral_Dg_sq_le).

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_six_pieces_book {x : ℝ} (hx : (1 : ℝ) ≤ x) :
  ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1 ∧
    0.640205997 ≤ A ∧ A ≤ 0.640205998 ∧
    -0.02109479 ≤ B ∧ B ≤ -0.02109477 ∧
    |C0| ≤ (6069 : ℝ) / 16000000000 ∧
    |C1| ≤ (743 : ℝ) / 8000000000 ∧
    0 ≤ Q0 ∧ Q0 ≤ (23 : ℝ) / 200000000 ∧
    |Q1| ≤ (851 : ℝ) / 10000000000 := by sorry

end Helfgott
