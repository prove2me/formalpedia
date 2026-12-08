-- Prove2me | Theorems.hex_7f.hex_02.Thm_Helfgott_Farc_pointwise_le_book_v2
-- name    : Helfgott.Farc_pointwise_le_book_v2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-08T10:14:57.765014+00:00
-- url     : https://prove2.me/theorems/7f0263cf-42d3-52ac-a3af-23f250a1404d
-- title:
--   Pointwise comparison of arc mass at two scales (book form, L-free)
-- statement:
--   Farc 的逐点跨尺度比较：在同一个 β 处，Q₀ 尺度的弧质量不超过 C 倍的 Q 尺度的弧质量。展开 Farc 后，对每个 q ∈ Qset Q₀，要么 |β| ≥ wrad(Q₀,q) 使左边为 0（右边非负），要么内层和给出 Σ_{b∈Bset q}‖expSum‖²；再用 Qset 的单调性（Q₀ ≤ Q）、��子 c 的权重 kap c·Gq(qt c, m_R(β)/qt c) 由 Gq_mR_le 控制、以及 L := ∏_{q∈Qset Q} q 带来的互素条件（素数 n > √x 不能整除 q̃ ≤ 2Q）完成比较。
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

theorem Farc_pointwise_le_book_v2 {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hx : 0 < x) (hδ₀ : 0 < δ₀)
    (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (ha : Summable fun n => ‖a n‖) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by
  sorry

end Helfgott
