-- Prove2me | Theorems.hex_d2.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p001_b032
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b032
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:22:51.346101+00:00
-- url     : https://prove2.me/theorems/d2ca30c2-b404-4d36-b9f0-daf214cdd075
-- title:
--   Hlawka distinct profile 1, finite certificate block 33
-- statement:
--   For p in [129/32,65/16], the canonical charts whose indices lie in [70,71) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b032 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
