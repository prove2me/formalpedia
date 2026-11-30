-- Prove2me | Theorems.hex_68.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c318023_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c318023_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:27:13.510074+00:00
-- url     : https://prove2.me/theorems/689308c3-ef37-42cb-a34c-0b23a1512b02
-- title:
--   Hlawka collision chart 318024, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[39/8,5]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c318023_s0 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : (0 : ℝ) ≤ ((2093/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2093/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(18093/50000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(18093/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36893/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(36893/50000 : ℝ)*X 1 2) := by sorry
