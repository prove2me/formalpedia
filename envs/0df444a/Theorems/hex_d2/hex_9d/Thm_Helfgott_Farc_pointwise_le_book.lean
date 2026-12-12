-- Prove2me | Theorems.hex_d2.hex_9d.Thm_Helfgott_Farc_pointwise_le_book
-- name    : Helfgott.Farc_pointwise_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T10:03:56.264906+00:00
-- url     : https://prove2.me/theorems/d29d4985-d9f5-5d3a-84e5-31192387b5a5
-- title:
--   Pointwise comparison of arc mass at two scales (book form)
-- statement:
--   Farc 的逐点单调性（跨尺度比较）：把 Q₀ 尺度下的弧质量用 Q 尺度下的弧质量控制，Farc a δ₀ Q₀ x β ≤ C·Farc a δ₀ Q x β。由两次 Farc_eq 展开后逐特征比较得到：导子 c 上的 |S_{Ψ⁻¹}|² 相同，而权重 (c/φ(c))κ_c Gq(qt c, m_{Q₀}(β)/qt c) 由 Gq_mR_le 与 m_R 的单调性控制到 C 倍的另一侧。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, theorem Farc_le (line 235)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Farc_pointwise_le_book {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (hqL₀ : ∀ q ∈ Qset Q₀, q ∣ L) (hqL : ∀ q ∈ Qset Q, q ∣ L) (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by
  sorry

end Helfgott
