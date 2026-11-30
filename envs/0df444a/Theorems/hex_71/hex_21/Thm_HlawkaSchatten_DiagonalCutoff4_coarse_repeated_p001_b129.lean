-- Prove2me | Theorems.hex_71.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b129
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b129
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:27:28.019375+00:00
-- url     : https://prove2.me/theorems/7121ce0f-190f-4f86-a74b-b1875cbcd896
-- title:
--   Hlawka repeated profile 1, finite certificate block 130
-- statement:
--   For p in [33/8,17/4], the canonical charts whose indices lie in [318,319) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b129 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 323) (hlo : 318 ≤ c.val) (hhi : c.val < 319)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
