-- Prove2me | Theorems.hex_62.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10055_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10055_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:22:14.829317+00:00
-- url     : https://prove2.me/theorems/62b62c70-68a2-4d65-ae79-099ba4b12be0
-- title:
--   Hlawka collision chart 10056, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[4,129/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10055_s3 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((5913/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5913/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(95401/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(95401/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(92561/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(92561/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((92539/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(92539/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(92913/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(92913/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9037/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9037/10000 : ℝ)*X 1 2) := by sorry
