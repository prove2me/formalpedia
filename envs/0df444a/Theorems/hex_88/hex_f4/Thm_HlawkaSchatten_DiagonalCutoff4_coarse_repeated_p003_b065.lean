-- Prove2me | Theorems.hex_88.hex_f4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p003_b065
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b065
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:53:44.862236+00:00
-- url     : https://prove2.me/theorems/88f4e498-bd46-4dca-8d52-b0dd32102abc
-- title:
--   Hlawka repeated profile 3, finite certificate block 66
-- statement:
--   For p in [35/8,9/2], the canonical charts whose indices lie in [195,198) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b065 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 323) (hlo : 195 ≤ c.val) (hhi : c.val < 198)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
