-- Prove2me | Theorems.hex_91.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c305063_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c305063_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:22:35.664267+00:00
-- url     : https://prove2.me/theorems/916109c8-8d89-4f86-8a8f-49014f6b076a
-- title:
--   Hlawka collision chart 305064, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[133/32,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c305063_s5 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((16351/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16351/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(66141/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(66141/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15883/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(15883/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((26183/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(26183/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53271/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(53271/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(50937/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(50937/100000 : ℝ)*X 1 2) := by sorry
