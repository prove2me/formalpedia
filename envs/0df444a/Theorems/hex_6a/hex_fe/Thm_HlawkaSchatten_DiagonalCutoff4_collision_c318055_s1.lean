-- Prove2me | Theorems.hex_6a.hex_fe.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c318055_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c318055_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:28:18.681309+00:00
-- url     : https://prove2.me/theorems/6afef2f4-0ab3-4871-8321-0f6ff8e6f619
-- title:
--   Hlawka collision chart 318056, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[39/8,79/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c318055_s1 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (79/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((76471/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(76471/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14711/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(14711/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(37339/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(37339/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((52171/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(52171/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51723/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51723/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(52127/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(52127/100000 : ℝ)*X 1 2) := by sorry
