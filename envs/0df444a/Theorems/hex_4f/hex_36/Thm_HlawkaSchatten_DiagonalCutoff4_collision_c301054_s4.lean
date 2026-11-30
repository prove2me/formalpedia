-- Prove2me | Theorems.hex_4f.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301054_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:31:51.899394+00:00
-- url     : https://prove2.me/theorems/4f363598-9c16-4cf5-a6fc-e28b375a5cd1
-- title:
--   Hlawka collision chart 301055, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301054_s4 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((64959/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(64959/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68271/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(68271/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-10543/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-10543/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((9243/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9243/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48297/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(48297/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-32701/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-32701/100000 : ℝ)*X 1 2) := by sorry
