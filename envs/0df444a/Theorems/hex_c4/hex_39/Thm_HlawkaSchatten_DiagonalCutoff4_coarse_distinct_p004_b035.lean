-- Prove2me | Theorems.hex_c4.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p004_b035
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_b035
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:19:38.646852+00:00
-- url     : https://prove2.me/theorems/c439720a-e722-4dca-93af-c773cccfc415
-- title:
--   Hlawka distinct profile 4, finite certificate block 36
-- statement:
--   For p in [33/8,133/32], the canonical charts whose indices lie in [78,79) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_b035 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (c : Fin 88) (hlo : 78 ≤ c.val) (hhi : c.val < 79)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
