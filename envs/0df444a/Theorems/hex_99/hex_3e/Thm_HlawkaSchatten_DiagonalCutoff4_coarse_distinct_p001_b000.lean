-- Prove2me | Theorems.hex_99.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p001_b000
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b000
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:15:17.103714+00:00
-- url     : https://prove2.me/theorems/993e768f-1707-40f7-99d8-ebc94ae1661d
-- title:
--   Hlawka distinct profile 1, finite certificate block 1
-- statement:
--   For p in [129/32,65/16], the canonical charts whose indices lie in [0,3) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b000 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (c : Fin 88) (hlo : 0 ≤ c.val) (hhi : c.val < 3)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
