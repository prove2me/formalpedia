-- Prove2me | Theorems.hex_d2.hex_69.Thm_SMACDiscovery_p020_packThirteenDisksInTriangle
-- name    : SMACDiscovery.p020_packThirteenDisksInTriangle
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:51:17.230742+00:00
-- url     : https://prove2.me/theorems/d2693070-379b-5260-b017-feec378c66b7
-- title:
--   SMAC 020　三角形内の円充填（正三角形内の13個ほか）
-- statement:
--   正三角形の各辺から中心までの距離が1以上、各中心間の距離が2以上となる13点が存在する辺長の範囲を特徴付ける。既知の厳密値の形式化。
-- source:
--   SMAC数学探索計画、2026-12-02、第2節 No.20。 https://leapsinbounds.org/constants/circle-in-equilateral-13/ https://prove2.me/my-missions/53afeb14-6655-40f2-b461-2ad3b7363c4e

import Mathlib

namespace SMACDiscovery

theorem p020_packThirteenDisksInTriangle :
  ∀ L : ℝ, (∃ x y : Fin 13 → ℝ,
    (∀ i, 1 ≤ y i ∧ 2 ≤ Real.sqrt 3 * x i - y i ∧ 2 ≤ Real.sqrt 3 * (L - x i) - y i) ∧
    ∀ i j, i ≠ j → 4 ≤ (x i - x j)^2 + (y i - y j)^2) ↔
    4 + 2 * Real.sqrt 6 / 3 + 10 * Real.sqrt 3 / 3 ≤ L := by sorry

end SMACDiscovery
