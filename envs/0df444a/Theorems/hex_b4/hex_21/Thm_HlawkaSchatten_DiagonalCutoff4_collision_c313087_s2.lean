-- Prove2me | Theorems.hex_b4.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c313087_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c313087_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:54:01.028763+00:00
-- url     : https://prove2.me/theorems/b42115eb-2f48-4293-91ba-d10986f0d829
-- title:
--   Hlawka collision chart 313088, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[73/16,37/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c313087_s2 (p : ℝ) (hpa : (73/16 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (169487/100000 : ℝ) (176973/100000 : ℝ) (78599/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((6011/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6011/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((6011/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(6011/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6011/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(6011/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4819/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4819/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((4819/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(4819/12500 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4819/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4819/12500 : ℝ)*X 1 2) := by sorry
