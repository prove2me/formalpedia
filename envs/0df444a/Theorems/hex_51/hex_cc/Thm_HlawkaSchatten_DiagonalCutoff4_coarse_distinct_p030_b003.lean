-- Prove2me | Theorems.hex_51.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p030_b003
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p030_b003
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:04:44.038599+00:00
-- url     : https://prove2.me/theorems/51cc65e0-941c-4ee7-899a-65ee1057c616
-- title:
--   Hlawka distinct profile 30, finite certificate block 4
-- statement:
--   For p in [95/16,6], the canonical charts whose indices lie in [9,12) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p030_b003 (p : ℝ) (hpa : (95/16 : ℝ) ≤ p) (hpb : p ≤ (6 : ℝ))
    (c : Fin 88) (hlo : 9 ≤ c.val) (hhi : c.val < 12)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (227753/100000 : ℝ) (31839/20000 : ℝ) (41553/50000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
