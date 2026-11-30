-- Prove2me | Theorems.hex_a9.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303061_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c303061_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:53:48.314375+00:00
-- url     : https://prove2.me/theorems/a9485fdb-a6fc-4ba8-b4ce-905fca858453
-- title:
--   Hlawka collision chart 303062, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[131/32,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c303061_s3 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev2 : (0 : ℝ) ≤ ((81661/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81661/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(81801/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(81801/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20001/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(20001/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((71081/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(71081/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73461/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(73461/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13881/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13881/20000 : ℝ)*X 1 2) := by sorry
