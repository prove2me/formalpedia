-- Prove2me | Theorems.hex_9e.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b015
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b015
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:59:38.621193+00:00
-- url     : https://prove2.me/theorems/9eb41f67-39f6-45b8-bf7f-2a90e1d0a98f
-- title:
--   Hlawka distinct profile 28, finite certificate block 16
-- statement:
--   For p in [91/16,93/16], the canonical charts whose indices lie in [36,38) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b015 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (c : Fin 88) (hlo : 36 ≤ c.val) (hhi : c.val < 38)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
