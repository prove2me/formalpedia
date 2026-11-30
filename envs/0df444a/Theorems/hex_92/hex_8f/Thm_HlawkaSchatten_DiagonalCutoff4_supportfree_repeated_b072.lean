-- Prove2me | Theorems.hex_92.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b072
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b072
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:17:34.263758+00:00
-- url     : https://prove2.me/theorems/928f6a79-9250-4d53-92a9-d9ba043b7815
-- title:
--   Reusable support-free repeated-chart block 216 to 218
-- statement:
--   For 19/4 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [216,219).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b072 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 216 ≤ c.val) (hhi : c.val < 219)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
