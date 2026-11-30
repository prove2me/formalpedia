-- Prove2me | Theorems.hex_6e.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10055_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10055_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:22:13.189006+00:00
-- url     : https://prove2.me/theorems/6e675898-b51f-4e9c-83b4-ceb8de232b38
-- title:
--   Hlawka collision chart 10056, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[4,129/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10055_s4 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((92539/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(92539/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(92913/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(92913/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9037/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9037/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5633/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5633/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90047/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(90047/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2751/3125 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2751/3125 : ℝ)*X 1 2) := by sorry
