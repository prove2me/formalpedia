-- Prove2me | Theorems.hex_4f.hex_38.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308045_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308045_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:21:27.329463+00:00
-- url     : https://prove2.me/theorems/4f38f1d3-92a8-41f4-b88f-e1b75eb0ba72
-- title:
--   Hlawka collision chart 308046, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[17/4,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308045_s2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((12563/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(12563/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-13477/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-13477/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15947/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(15947/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2049/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2049/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-37349/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-37349/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10239/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10239/25000 : ℝ)*X 1 2) := by sorry
