-- Prove2me | Theorems.hex_d7.hex_7c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c305060_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c305060_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:57:12.067731+00:00
-- url     : https://prove2.me/theorems/d77cf12d-c1e8-4746-82e3-f8a9bd582b8d
-- title:
--   Hlawka collision chart 305061, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[133/32,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c305060_s3 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]])
    (hprev2 : (0 : ℝ) ≤ ((84723/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(84723/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1711/2000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1711/2000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-75157/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-75157/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((73437/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(73437/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75101/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75101/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-61741/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-61741/100000 : ℝ)*X 1 2) := by sorry
