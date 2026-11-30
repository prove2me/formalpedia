-- Prove2me | Theorems.hex_50.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302061_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:23:59.191772+00:00
-- url     : https://prove2.me/theorems/50593638-8927-4093-beb4-20e3cb4677b9
-- title:
--   Hlawka collision chart 302062, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[65/16,131/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302061_s6 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev5 : (0 : ℝ) ≤ ((52273/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(52273/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2941/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2941/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(26719/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(26719/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((33917/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(33917/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39177/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(39177/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8989/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8989/25000 : ℝ)*X 1 2) := by sorry
