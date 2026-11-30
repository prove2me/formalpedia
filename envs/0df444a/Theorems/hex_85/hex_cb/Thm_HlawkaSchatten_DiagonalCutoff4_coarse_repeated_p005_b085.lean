-- Prove2me | Theorems.hex_85.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p005_b085
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p005_b085
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:58:15.531969+00:00
-- url     : https://prove2.me/theorems/85cbafcd-4d3b-40a6-9521-ed80978a3bb0
-- title:
--   Hlawka repeated profile 5, finite certificate block 86
-- statement:
--   For p in [37/8,19/4], the canonical charts whose indices lie in [255,258) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p005_b085 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (19/4 : ℝ))
    (c : Fin 323) (hlo : 255 ≤ c.val) (hhi : c.val < 258)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
