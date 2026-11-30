-- Prove2me | Theorems.hex_ca.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c317054_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c317054_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:21:32.673761+00:00
-- url     : https://prove2.me/theorems/ca195915-fc80-4607-a8eb-0722b2de2185
-- title:
--   Hlawka collision chart 317055, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[77/16,39/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c317054_s0 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]]) : (0 : ℝ) ≤ ((73497/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(73497/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(77167/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(77167/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-13601/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-13601/20000 : ℝ)*X 1 2) := by sorry
