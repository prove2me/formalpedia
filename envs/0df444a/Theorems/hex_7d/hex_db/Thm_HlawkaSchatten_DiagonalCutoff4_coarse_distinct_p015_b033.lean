-- Prove2me | Theorems.hex_7d.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p015_b033
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p015_b033
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:06:13.383524+00:00
-- url     : https://prove2.me/theorems/7ddb5a96-c3c4-45d3-95cd-6ac3c05ada37
-- title:
--   Hlawka distinct profile 15, finite certificate block 34
-- statement:
--   For p in [75/16,19/4], the canonical charts whose indices lie in [82,85) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p015_b033 (p : ℝ) (hpa : (75/16 : ℝ) ≤ p) (hpb : p ≤ (19/4 : ℝ))
    (c : Fin 88) (hlo : 82 ≤ c.val) (hhi : c.val < 85)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (174659/100000 : ℝ) (34911/20000 : ℝ) (15821/20000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
