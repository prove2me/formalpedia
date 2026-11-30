-- Prove2me | Theorems.hex_51.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316049_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316049_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:14:04.914978+00:00
-- url     : https://prove2.me/theorems/5189c047-a121-4b10-8af3-e2b629221867
-- title:
--   Hlawka collision chart 316050, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[19/4,39/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316049_s0 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]]) : (0 : ℝ) ≤ ((72571/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(72571/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(72577/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(72577/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(16149/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(16149/100000 : ℝ)*X 1 2) := by sorry
