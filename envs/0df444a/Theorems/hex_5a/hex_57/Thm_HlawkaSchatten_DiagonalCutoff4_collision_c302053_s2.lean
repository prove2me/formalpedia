-- Prove2me | Theorems.hex_5a.hex_57.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302053_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:17:27.585253+00:00
-- url     : https://prove2.me/theorems/5a57b4a7-f2c8-46e1-b6c8-8942d9e4f215
-- title:
--   Hlawka collision chart 302054, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[65/16,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302053_s2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((90171/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(90171/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18521/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18521/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46103/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(46103/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((84841/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(84841/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(88067/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(88067/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21857/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(21857/25000 : ℝ)*X 1 2) := by sorry
