-- Prove2me | Theorems.hex_d8.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c318063_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c318063_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:29:28.082701+00:00
-- url     : https://prove2.me/theorems/d81a2aa2-c9e4-4981-a415-bb628fdcb840
-- title:
--   Hlawka collision chart 318064, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[39/8,79/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c318063_s2 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (79/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((53743/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(53743/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(27101/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(27101/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(12973/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(12973/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1683/5000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1683/5000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4271/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4271/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(32659/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(32659/100000 : ℝ)*X 1 2) := by sorry
