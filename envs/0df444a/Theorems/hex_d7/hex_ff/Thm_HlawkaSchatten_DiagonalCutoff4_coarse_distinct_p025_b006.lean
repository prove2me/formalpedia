-- Prove2me | Theorems.hex_d7.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b006
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p025_b006
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:50:39.469095+00:00
-- url     : https://prove2.me/theorems/d7ffaf89-16bf-41d3-b52b-e9b77bc29782
-- title:
--   Hlawka distinct profile 25, finite certificate block 7
-- statement:
--   For p in [85/16,87/16], the canonical charts whose indices lie in [15,17) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p025_b006 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ))
    (c : Fin 88) (hlo : 15 ≤ c.val) (hhi : c.val < 17)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
