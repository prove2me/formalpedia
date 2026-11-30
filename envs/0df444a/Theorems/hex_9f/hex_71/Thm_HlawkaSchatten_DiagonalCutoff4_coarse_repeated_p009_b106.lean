-- Prove2me | Theorems.hex_9f.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p009_b106
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p009_b106
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:42:32.238002+00:00
-- url     : https://prove2.me/theorems/9f7144c6-7db4-4207-b673-e4528cb00781
-- title:
--   Hlawka repeated profile 9, finite certificate block 107
-- statement:
--   For p in [41/8,21/4], the canonical charts whose indices lie in [318,321) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p009_b106 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (21/4 : ℝ))
    (c : Fin 323) (hlo : 318 ≤ c.val) (hhi : c.val < 321)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
