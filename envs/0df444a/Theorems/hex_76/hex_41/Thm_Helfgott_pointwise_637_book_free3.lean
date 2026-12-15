-- Prove2me | Theorems.hex_76.hex_41.Thm_Helfgott_pointwise_637_book_free3
-- name    : Helfgott.pointwise_637_book_free3
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T16:26:56.683104+00:00
-- url     : https://prove2.me/theorems/76411718-264b-559a-abf5-88fdc08dc7c6
-- title:
--   Helfgott.pointwise_637_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.pointwise_637_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.pointwise_637_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open Real MeasureTheory

namespace Helfgott

theorem pointwise_637_book_free3 {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β)
    {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    √(TernaryGoldbach.MinorArcs.S1 x U W) *
      (√(TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤
      W * TernaryGoldbach.MinorArcs.G637 x U V q β W := by sorry

end Helfgott
