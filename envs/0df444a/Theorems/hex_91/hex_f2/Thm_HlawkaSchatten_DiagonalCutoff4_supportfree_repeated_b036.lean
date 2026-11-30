-- Prove2me | Theorems.hex_91.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b036
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b036
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:02:28.746281+00:00
-- url     : https://prove2.me/theorems/91f232c3-4093-4094-b078-2b5f9557cffa
-- title:
--   Reusable support-free repeated-chart block 108 to 110
-- statement:
--   For 37/8 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [108,111).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b036 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 108 ≤ c.val) (hhi : c.val < 111)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
