-- Prove2me | Theorems.hex_b7.hex_85.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312053_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312053_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:20:25.393077+00:00
-- url     : https://prove2.me/theorems/b785fcf7-09b5-4d9d-8f20-0bb03108be95
-- title:
--   Hlawka collision chart 312054, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312053_s3 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev2 : (0 : ℝ) ≤ ((39293/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39293/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9137/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(9137/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44009/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(44009/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((3991/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(3991/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10003/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(10003/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(19727/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(19727/100000 : ℝ)*X 1 2) := by sorry
