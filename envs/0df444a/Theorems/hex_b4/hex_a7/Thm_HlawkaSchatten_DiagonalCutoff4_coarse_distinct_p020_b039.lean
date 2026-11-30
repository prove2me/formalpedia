-- Prove2me | Theorems.hex_b4.hex_a7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p020_b039
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p020_b039
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:36:10.649769+00:00
-- url     : https://prove2.me/theorems/b4a72c5e-653f-4956-bd53-856deb8157b6
-- title:
--   Hlawka distinct profile 20, finite certificate block 40
-- statement:
--   For p in [5,81/16], the canonical charts whose indices lie in [75,76) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p020_b039 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (81/16 : ℝ))
    (c : Fin 88) (hlo : 75 ≤ c.val) (hhi : c.val < 76)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
