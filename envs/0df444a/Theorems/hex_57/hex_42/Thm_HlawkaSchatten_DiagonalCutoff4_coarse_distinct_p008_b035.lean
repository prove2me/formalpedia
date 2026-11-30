-- Prove2me | Theorems.hex_57.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p008_b035
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b035
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:16:38.576647+00:00
-- url     : https://prove2.me/theorems/5742576c-b552-49c2-8080-88ec66f28884
-- title:
--   Hlawka distinct profile 8, finite certificate block 36
-- statement:
--   For p in [17/4,69/16], the canonical charts whose indices lie in [73,77) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b035 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (c : Fin 88) (hlo : 73 ≤ c.val) (hhi : c.val < 77)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
