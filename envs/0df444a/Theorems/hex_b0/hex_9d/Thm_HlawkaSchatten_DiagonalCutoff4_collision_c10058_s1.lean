-- Prove2me | Theorems.hex_b0.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10058_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:25:44.629997+00:00
-- url     : https://prove2.me/theorems/b09ddc2f-f344-4d68-a2a0-c5013d4043d9
-- title:
--   Hlawka collision chart 10059, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10058_s1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46623/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(46623/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-18947/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-18947/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((98249/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(98249/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(177/200 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(177/200 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-44067/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-44067/50000 : ℝ)*X 1 2) := by sorry
