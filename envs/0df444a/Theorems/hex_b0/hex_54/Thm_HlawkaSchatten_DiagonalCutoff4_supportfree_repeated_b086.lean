-- Prove2me | Theorems.hex_b0.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b086
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b086
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:27:48.028717+00:00
-- url     : https://prove2.me/theorems/b0548fc9-064a-4266-b180-54f42c28a3d9
-- title:
--   Reusable support-free repeated-chart block 258 to 260
-- statement:
--   For 17/4 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [258,261).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b086 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 258 ≤ c.val) (hhi : c.val < 261)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
