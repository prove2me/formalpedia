-- Prove2me | Theorems.hex_cf.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b120
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b120
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:26:38.365005+00:00
-- url     : https://prove2.me/theorems/cf86c11b-70a1-4cec-a61a-bb9ea7b6819b
-- title:
--   Hlawka repeated profile 1, finite certificate block 121
-- statement:
--   For p in [33/8,17/4], the canonical charts whose indices lie in [303,305) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b120 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 323) (hlo : 303 ≤ c.val) (hhi : c.val < 305)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
