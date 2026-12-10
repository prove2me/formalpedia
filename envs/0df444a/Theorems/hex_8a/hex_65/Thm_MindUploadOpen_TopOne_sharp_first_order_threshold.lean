-- Prove2me | Theorems.hex_8a.hex_65.Thm_MindUploadOpen_TopOne_sharp_first_order_threshold
-- name    : MindUploadOpen.TopOne.sharp_first_order_threshold
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T15:15:39.61264+00:00
-- url     : https://prove2.me/theorems/8a65cc1e-1eef-5dc2-b708-7a621f209b2d
-- title:
--   Theorem 1 — 完全想起の一次容量しきい値
-- statement:
--   nとdがともに無限大になる任意の列を考えます。d²/(n log n)が最終的に2より一様に正の幅だけ大きければ、完全想起可能性の確率は1に収束します。最終的に2より一様に正の幅だけ小さければ、同じ確率は0に収束します。二つの含意をともに要求します。原著のliminf・limsup条件と同値の一様な余裕で記述しています。
-- source:
--   Barnfield, Kim, Nichani, Lee and Lu, Sharp Capacity Thresholds in Linear Associative Memory: From Top-1 Retrieval to Tail-Average Learning, arXiv:2605.05189v2 (19 Aug 2026), Sections 1-2, equations (1)-(3), (12)-(13), (22), Conjecture 1. https://arxiv.org/html/2605.05189v2 Theorem 1(i)-(ii). 既知の研究結果であり、未解決目標として数えません。

import Definitions.hex_4d.hex_6b.Def_MOP_TopOne

namespace MindUploadOpen.TopOne
open Filter
theorem sharp_first_order_threshold (n d : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop) :
    ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, 2 + ε ≤ dimensionRatio (n k) (d k)) →
      Tendsto (fun k => retrievalProbability (n k) (d k)) atTop (nhds 1)) ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, dimensionRatio (n k) (d k) ≤ 2 - ε) →
      Tendsto (fun k => retrievalProbability (n k) (d k)) atTop (nhds 0)) := by sorry
end MindUploadOpen.TopOne
