-- Prove2me | Theorems.hex_c5.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304063_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304063_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:35:55.563897+00:00
-- url     : https://prove2.me/theorems/c53e302e-3303-49a1-a2fa-d21b47f3e661
-- title:
--   Hlawka collision chart 304064, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304063_s3 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((10769/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10769/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86079/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(86079/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(41617/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(41617/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((499/625 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(499/625 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(80013/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(80013/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(77133/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(77133/100000 : ℝ)*X 1 2) := by sorry
