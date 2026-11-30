-- Prove2me | Theorems.hex_d6.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306082_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306082_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:40:46.739998+00:00
-- url     : https://prove2.me/theorems/d6476af3-2fa9-4dfb-90d8-93ccf2b0a85f
-- title:
--   Hlawka collision chart 306083, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306082_s1 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((41581/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(41581/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((47363/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(47363/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(85881/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(85881/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((12621/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(12621/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((77549/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(77549/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(64439/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(64439/100000 : ℝ)*X 1 2) := by sorry
