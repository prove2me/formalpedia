-- Prove2me | Theorems.hex_80.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c320053_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c320053_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:36:49.512416+00:00
-- url     : https://prove2.me/theorems/804c0194-5ca0-4fc4-93aa-bf05ec6dc4e3
-- title:
--   Hlawka collision chart 320054, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[5,41/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c320053_s2 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((20713/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20713/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48357/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(48357/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46191/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(46191/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1179/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1179/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5911/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5911/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2879/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2879/12500 : ℝ)*X 1 2) := by sorry
