-- Prove2me | Theorems.hex_8c.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10085_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10085_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:38:02.42909+00:00
-- url     : https://prove2.me/theorems/8cdefeeb-16fc-45a1-9ede-4b0aeebe117d
-- title:
--   Hlawka collision chart 10086, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10085_s1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((29961/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(29961/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-24791/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-24791/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55639/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(55639/100000 : ℝ)*X 1 2)) : False := by sorry
