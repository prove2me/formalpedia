-- Prove2me | Theorems.hex_a1.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b033
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p021_b033
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:39:35.923018+00:00
-- url     : https://prove2.me/theorems/a10880b5-036f-4200-945a-e7f7abc5ddcb
-- title:
--   Hlawka distinct profile 21, finite certificate block 34
-- statement:
--   For p in [81/16,41/8], the canonical charts whose indices lie in [57,58) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p021_b033 (p : ℝ) (hpa : (81/16 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (c : Fin 88) (hlo : 57 ≤ c.val) (hhi : c.val < 58)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
