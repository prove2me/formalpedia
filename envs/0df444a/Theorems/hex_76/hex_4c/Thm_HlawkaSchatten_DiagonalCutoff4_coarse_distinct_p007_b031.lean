-- Prove2me | Theorems.hex_76.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p007_b031
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p007_b031
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:01:04.150983+00:00
-- url     : https://prove2.me/theorems/764cf128-7564-479b-81eb-779b98b4c97d
-- title:
--   Hlawka distinct profile 7, finite certificate block 32
-- statement:
--   For p in [135/32,17/4], the canonical charts whose indices lie in [68,69) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p007_b031 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 88) (hlo : 68 ≤ c.val) (hhi : c.val < 69)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
