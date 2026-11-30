-- Prove2me | Theorems.hex_bb.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308060_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308060_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:24:09.1548+00:00
-- url     : https://prove2.me/theorems/bb1169d0-3597-4934-991f-89e911270e7f
-- title:
--   Hlawka collision chart 308061, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308060_s3 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]])
    (hprev2 : (0 : ℝ) ≤ ((71997/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(71997/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73427/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(73427/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-5999/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-5999/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((22581/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(22581/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(49211/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(49211/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-33241/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-33241/100000 : ℝ)*X 1 2) := by sorry
