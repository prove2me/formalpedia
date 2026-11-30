-- Prove2me | Theorems.hex_bc.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b087
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b087
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:30:49.282286+00:00
-- url     : https://prove2.me/theorems/bc11ffd3-75bb-42af-be70-6315d6d83fc2
-- title:
--   Reusable support-free repeated-chart block 261 to 263
-- statement:
--   For 39/8 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [261,264).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b087 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 261 ≤ c.val) (hhi : c.val < 264)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
