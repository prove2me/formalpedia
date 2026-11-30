-- Prove2me | Theorems.hex_4d.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c313083_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c313083_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:53:44.61455+00:00
-- url     : https://prove2.me/theorems/4d544366-9711-408a-a6fa-2bb7b5cdc258
-- title:
--   Hlawka collision chart 313084, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[73/16,37/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c313083_s1 (p : ℝ) (hpa : (73/16 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (169487/100000 : ℝ) (176973/100000 : ℝ) (78599/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((72471/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(72471/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((36847/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(36847/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(79577/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(79577/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((10903/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10903/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((38337/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(38337/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(47089/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(47089/100000 : ℝ)*X 1 2) := by sorry
