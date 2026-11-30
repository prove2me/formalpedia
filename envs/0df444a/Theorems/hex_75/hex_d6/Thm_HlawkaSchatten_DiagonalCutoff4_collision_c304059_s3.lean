-- Prove2me | Theorems.hex_75.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304059_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304059_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:34:03.709343+00:00
-- url     : https://prove2.me/theorems/75d60761-c847-48f9-a853-6706fdd59a81
-- title:
--   Hlawka collision chart 304060, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304059_s3 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((90141/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(90141/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3609/4000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3609/4000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(7579/10000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(7579/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((8379/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8379/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(41617/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(41617/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(64053/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(64053/100000 : ℝ)*X 1 2) := by sorry
