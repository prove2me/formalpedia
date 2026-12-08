-- Prove2me | Theorems.hex_bd.hex_57.Thm_Helfgott_Farc_integral_le_book
-- name    : Helfgott.Farc_integral_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T08:38:34.918354+00:00
-- url     : https://prove2.me/theorems/bd57a441-f3ff-510c-b60f-35bfd7eb08ca
-- title:
--   Integral of the arc mass bounded by the large-sieve weight sum (book form)
-- statement:
--   大弧点质量 Farc 在 Ioo(-δ₀Q₀/x, δ₀Q₀/x) 上的积分被大筛界控制：∫Farc ≤ C·Σ_n‖aₙ‖²，其中 a 支撑在素数 n > √x 上，δ₀Q₀² ≤ x/2，常数 C 由权重的单调比较 Gq(q, 2Q₀/(sq)) ≤ C·Gq(q, 2√(x/2δ₀)/(sq)) 给出。这是 §12.1 大弧估计的解析核心：Farc 的特征展开 + Bombieri 恒等式 + Σ_q wq(q,c)/φ(q) 折叠成 Gq 权重。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, theorem prop_12_1_2 core step (Farc_le + weight_sum, lines 235-301)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Farc_integral_le_book {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  sorry

end Helfgott
