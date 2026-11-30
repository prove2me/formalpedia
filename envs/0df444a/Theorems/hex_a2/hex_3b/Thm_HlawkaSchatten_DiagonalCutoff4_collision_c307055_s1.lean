-- Prove2me | Theorems.hex_a2.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c307055_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c307055_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:01:53.588641+00:00
-- url     : https://prove2.me/theorems/a23bf5f9-0b8b-465f-bd0b-de082cdcf41e
-- title:
--   Hlawka collision chart 307056, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[135/32,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c307055_s1 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((46657/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(46657/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(23273/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(23273/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46339/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(46339/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21587/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21587/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85131/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(85131/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85319/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85319/100000 : ℝ)*X 1 2) := by sorry
