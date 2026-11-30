-- Prove2me | Theorems.hex_82.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308055_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308055_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:23:12.396931+00:00
-- url     : https://prove2.me/theorems/82fb886c-1660-44fa-a977-d09f3ff73de0
-- title:
--   Hlawka collision chart 308056, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308055_s6 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev5 : (0 : ℝ) ≤ ((30559/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(30559/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31439/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31439/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3863/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3863/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21579/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21579/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(179/800 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(179/800 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21849/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(21849/100000 : ℝ)*X 1 2) := by sorry
