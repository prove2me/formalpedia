-- Prove2me | Theorems.hex_58.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p003_b039
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b039
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:52:38.579963+00:00
-- url     : https://prove2.me/theorems/58e2488a-c458-49b4-9809-32304845c0af
-- title:
--   Hlawka repeated profile 3, finite certificate block 40
-- statement:
--   For p in [35/8,9/2], the canonical charts whose indices lie in [117,120) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b039 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 323) (hlo : 117 ≤ c.val) (hhi : c.val < 120)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
