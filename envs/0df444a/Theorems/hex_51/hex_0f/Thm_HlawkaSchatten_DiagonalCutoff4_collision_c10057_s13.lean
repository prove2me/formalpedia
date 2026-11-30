-- Prove2me | Theorems.hex_51.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s13
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10057_s13
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:24:15.707385+00:00
-- url     : https://prove2.me/theorems/510f545b-8dd2-4557-99ea-e3bbcaa0c1a9
-- title:
--   Hlawka collision chart 10058, bounded proof step 14
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10057_s13 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]])
    (hprev12 : (0 : ℝ) ≤ ((1407/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1407/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1407/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1407/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(67/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(67/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6803/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6803/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6803/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(6803/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(31/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(31/100000 : ℝ)*X 1 2) := by sorry
