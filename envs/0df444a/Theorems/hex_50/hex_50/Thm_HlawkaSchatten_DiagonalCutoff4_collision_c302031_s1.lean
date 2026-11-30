-- Prove2me | Theorems.hex_50.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302031_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302031_s1
-- status  : Open
-- author  : @shivm
-- created : 2026-10-28T15:16:26.035969+00:00
-- url     : https://prove2.me/theorems/5050d20a-697b-44e4-80a2-6fc8aac2e091
-- title:
--   Hlawka collision chart 302032, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[65/16,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302031_s1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((42159/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42159/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(16859/20000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(16859/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(47539/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(47539/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((71291/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(71291/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(6317/12500 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(6317/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(507/625 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(507/625 : ℝ)*X 1 2) := by sorry
