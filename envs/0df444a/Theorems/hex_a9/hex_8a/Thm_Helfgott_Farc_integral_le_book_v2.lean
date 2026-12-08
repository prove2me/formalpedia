-- Prove2me | Theorems.hex_a9.hex_8a.Thm_Helfgott_Farc_integral_le_book_v2
-- name    : Helfgott.Farc_integral_le_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T12:30:12.839396+00:00
-- url     : https://prove2.me/theorems/a98ad33b-255a-5749-a407-5132886c18b4
-- title:
--   Integral of the arc mass bounded by the large-sieve weight sum (book form, x ≥ 4)
-- statement:
--   当 x ≥ 4、δ₀ ≥ 1、Q₀ ≥ 1 且 δ₀Q₀² ≤ x/2 时，把逐点比较（Q₀ 尺度与 Q = √(x/(2δ₀)) 尺度）积到区间 Ioo(−δ₀Q₀/x)(δ₀Q₀/x) 上，得到 ∫ Farc(Q₀) ≤ C·∑'‖a n‖²。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, prop_12_1_2 core step (Farc_le + weight_sum), corrected with x ≥ 4

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Farc_integral_le_book_v2 {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2) (hx4 : 4 ≤ x)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  sorry

end Helfgott
