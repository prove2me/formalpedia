-- Prove2me | Theorems.hex_7f.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308058_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308058_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:23:37.188986+00:00
-- url     : https://prove2.me/theorems/7f5ee327-3ce6-4b98-ab63-95a31748a77b
-- title:
--   Hlawka collision chart 308059, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308058_s1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((94261/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(94261/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10871/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(10871/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-82411/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-82411/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((82213/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(82213/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(37299/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(37299/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-15289/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-15289/25000 : ℝ)*X 1 2) := by sorry
