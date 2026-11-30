-- Prove2me | Theorems.hex_b8.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b023
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b023
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:59:43.76377+00:00
-- url     : https://prove2.me/theorems/b8e25790-e3f3-461e-ac71-4615b1f323c1
-- title:
--   Hlawka distinct profile 28, finite certificate block 24
-- statement:
--   For p in [91/16,93/16], the canonical charts whose indices lie in [50,51) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b023 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (c : Fin 88) (hlo : 50 ≤ c.val) (hhi : c.val < 51)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
