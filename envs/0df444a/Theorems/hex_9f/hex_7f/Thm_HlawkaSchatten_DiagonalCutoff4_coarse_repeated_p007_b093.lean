-- Prove2me | Theorems.hex_9f.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p007_b093
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p007_b093
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:27:12.684911+00:00
-- url     : https://prove2.me/theorems/9f7f3ea5-8596-48bb-8a02-b2577ce4d19b
-- title:
--   Hlawka repeated profile 7, finite certificate block 94
-- statement:
--   For p in [39/8,5], the canonical charts whose indices lie in [279,282) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p007_b093 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (c : Fin 323) (hlo : 279 ≤ c.val) (hhi : c.val < 282)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
