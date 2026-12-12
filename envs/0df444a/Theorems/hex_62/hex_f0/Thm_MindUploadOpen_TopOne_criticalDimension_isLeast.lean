-- Prove2me | Theorems.hex_62.hex_f0.Thm_MindUploadOpen_TopOne_criticalDimension_isLeast
-- name    : MindUploadOpen.TopOne.criticalDimension_isLeast
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T12:59:17.171485+00:00
-- url     : https://prove2.me/theorems/62f0fc46-8b11-5739-a33f-bde9970d278d
-- title:
--   中央値臨界次元の存在と最小性
-- statement:
--   任意の自然数nに対し、定義した臨界次元は正で完全想起可能性の確率が1/2以上であり、その条件を満たすどの正の整数次元以下でもあります。n=0,1も含みます。
-- source:
--   Barnfield, Kim, Nichani, Lee and Lu, Sharp Capacity Thresholds in Linear Associative Memory: From Top-1 Retrieval to Tail-Average Learning, arXiv:2605.05189v2 (19 Aug 2026), Sections 1-2, equations (1)-(3), (12)-(13), (22), Conjecture 1. https://arxiv.org/html/2605.05189v2 これは原著の番号付き定理ではなく、Conjecture 1の最小次元を適格にするための既知の線形代数的補助結果です。d≥max(n,1)でのガウス行列のほとんど確実な全列階数から従う形です。

import Definitions.hex_4d.hex_6b.Def_MOP_TopOne

namespace MindUploadOpen.TopOne
theorem criticalDimension_isLeast (n : ℕ) :
    IsLeast {d : ℕ | 0 < d ∧ (1 / 2 : ℝ) ≤ retrievalProbability n d}
      (criticalDimension n) := by sorry
end MindUploadOpen.TopOne
