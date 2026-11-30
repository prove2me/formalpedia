-- Prove2me | Theorems.hex_82.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p005_b037
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p005_b037
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:55:40.220162+00:00
-- url     : https://prove2.me/theorems/820f3b81-eea8-4289-9374-a25a8671012a
-- title:
--   Hlawka distinct profile 5, finite certificate block 38
-- statement:
--   For p in [133/32,67/16], the canonical charts whose indices lie in [85,88) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p005_b037 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (c : Fin 88) (hlo : 85 ≤ c.val) (hhi : c.val < 88)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
