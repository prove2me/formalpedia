-- Prove2me | Theorems.hex_b1.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302053_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:17:39.0881+00:00
-- url     : https://prove2.me/theorems/b119a0ee-b4c7-43ae-bdb8-7e25a5773aeb
-- title:
--   Hlawka collision chart 302054, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[65/16,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302053_s6 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev5 : (0 : ℝ) ≤ ((55539/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(55539/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(64833/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(64833/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31871/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(31871/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5027/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5027/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(45991/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(45991/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8919/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8919/20000 : ℝ)*X 1 2) := by sorry
