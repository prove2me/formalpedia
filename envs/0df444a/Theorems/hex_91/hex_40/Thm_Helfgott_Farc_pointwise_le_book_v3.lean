-- Prove2me | Theorems.hex_91.hex_40.Thm_Helfgott_Farc_pointwise_le_book_v3
-- name    : Helfgott.Farc_pointwise_le_book_v3
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:50:28.377392+00:00
-- url     : https://prove2.me/theorems/91407122-87bb-5a39-999a-6319c02a589c
-- title:
--   Pointwise comparison of arc mass at two scales (book form, L-free, corrected)
-- statement:
--   **Farc 的逐点跨尺度比较（修正版）。** 设 $a$ 只在大于 $\sqrt{x}$ 的素数上有非零值，$0<x$、$4\le x$、$\delta_0>0$，且 $1\le Q_0\le Q\le\sqrt{x}$。若对每个偶数 $q\le 2Q_0$ 与每个 $1\le s\le 2Q_0/q$ 都有 $G_q(2Q_0/(sq))\le C\,G_q(2Q/(sq))$，则在同一 $\beta$ 处，$Q_0$ 尺度的弧质量不超过 $C$ 倍的 $Q$ 尺度弧质量：$\mathrm{Farc}(a,\delta_0,Q_0,x,\beta)\le C\,\mathrm{Farc}(a,\delta_0,Q,x,\beta)$。
--
--   说明：这是对旧节点 `Helfgott.Farc_pointwise_le_book_v2` 的修正。旧陈述缺少 $4\le x$ 与 $Q\le\sqrt{x}$，导致字符展开所需的互素条件（素数 $n>\sqrt{x}$ 不整除 $\tilde q\le 2Q$）无法成立；补上这两个假设后，正是 Helfgott 大型筛法在主弧估计中的实际取值范围，证明可由 $L=\prod_{q\in Qset Q}q$ 与已证明的 `totient_mul_sum_units_lift_book`、`sum_Bset_eq_units_book`、`Gq_mR_le_book` 直接完成。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, theorem Farc_le (line 235); corrected hypotheses 4 ≤ x and Q ≤ √x

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Farc_pointwise_le_book_v3 {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hx : 0 < x) (hx4 : 4 ≤ x) (hδ₀ : 0 < δ₀)
    (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hQx : Q ≤ √x) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (ha : Summable fun n => ‖a n‖) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by sorry

end Helfgott
