-- Prove2me | Theorems.hex_5a.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10054_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:21:48.01282+00:00
-- url     : https://prove2.me/theorems/5a5a6ecb-9aba-4a03-b6b0-e21dbd3416ad
-- title:
--   Hlawka collision chart 10055, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[4,129/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10054_s3 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((20929/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20929/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21877/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(21877/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-68769/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-68769/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((36539/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(36539/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(76799/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(76799/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-7523/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-7523/12500 : ℝ)*X 1 2) := by sorry
