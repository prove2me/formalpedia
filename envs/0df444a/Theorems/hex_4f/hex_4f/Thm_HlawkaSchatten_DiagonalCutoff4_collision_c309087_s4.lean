-- Prove2me | Theorems.hex_4f.hex_4f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309087_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309087_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:43:52.844051+00:00
-- url     : https://prove2.me/theorems/4f4f6b94-d266-4fe5-8fe3-2f889cb574b8
-- title:
--   Hlawka collision chart 309088, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309087_s4 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((40033/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(40033/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((40033/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(40033/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40033/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(40033/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((14237/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14237/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((14237/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(14237/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14237/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(14237/50000 : ℝ)*X 1 2) := by sorry
