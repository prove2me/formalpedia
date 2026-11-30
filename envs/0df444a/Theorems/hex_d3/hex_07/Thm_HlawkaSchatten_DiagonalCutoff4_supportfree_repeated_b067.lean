-- Prove2me | Theorems.hex_d3.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b067
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b067
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:17:31.495766+00:00
-- url     : https://prove2.me/theorems/d3078a2d-9b17-4381-b76e-d254b9d4fbc1
-- title:
--   Reusable support-free repeated-chart block 201 to 203
-- statement:
--   For 19/4 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [201,204).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b067 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 201 ≤ c.val) (hhi : c.val < 204)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
