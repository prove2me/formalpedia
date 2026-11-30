-- Prove2me | Theorems.hex_ba.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b068
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b068
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:30:52.573428+00:00
-- url     : https://prove2.me/theorems/ba7afbe3-0d0d-45c4-918f-d00cda004933
-- title:
--   Reusable support-free repeated-chart block 204 to 206
-- statement:
--   For 39/8 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [204,207).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b068 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 204 ≤ c.val) (hhi : c.val < 207)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
