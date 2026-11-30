-- Prove2me | Theorems.hex_a4.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306053_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306053_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:35:01.051926+00:00
-- url     : https://prove2.me/theorems/a4fa5e82-8595-4b84-a261-bf938e318caa
-- title:
--   Hlawka collision chart 306054, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[67/16,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306053_s6 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev5 : (0 : ℝ) ≤ ((29567/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(29567/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34201/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(34201/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3293/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3293/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1861/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1861/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9053/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(9053/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4479/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4479/25000 : ℝ)*X 1 2) := by sorry
