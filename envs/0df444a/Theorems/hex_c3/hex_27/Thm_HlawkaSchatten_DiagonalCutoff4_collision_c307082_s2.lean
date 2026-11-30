-- Prove2me | Theorems.hex_c3.hex_27.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c307082_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c307082_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:05:51.83862+00:00
-- url     : https://prove2.me/theorems/c3276c45-2177-4623-b58f-e56ecb6b8821
-- title:
--   Hlawka collision chart 307083, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[135/32,17/4]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c307082_s2 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((58169/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(58169/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((9183/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(9183/12500 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(30363/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(30363/50000 : ℝ)*X 1 2)) : False := by sorry
