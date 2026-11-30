-- Prove2me | Theorems.hex_d0.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c307087_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c307087_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:06:13.474989+00:00
-- url     : https://prove2.me/theorems/d0c1f14d-1c74-47f7-bc0d-23113942d93b
-- title:
--   Hlawka collision chart 307088, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[135/32,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c307087_s3 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((65781/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(65781/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((65781/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(65781/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(65781/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(65781/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((48027/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48027/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((48027/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(48027/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48027/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(48027/100000 : ℝ)*X 1 2) := by sorry
