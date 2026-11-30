-- Prove2me | Theorems.hex_ca.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304052_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:31:31.713102+00:00
-- url     : https://prove2.me/theorems/ca7a8a81-f7c6-4963-9dd7-84a3de0bd542
-- title:
--   Hlawka collision chart 304053, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[33/8,17/4]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304052_s5 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]])
    (hprev4 : (0 : ℝ) ≤ ((16929/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16929/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18903/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18903/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-10299/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-10299/100000 : ℝ)*X 1 2)) : False := by sorry
