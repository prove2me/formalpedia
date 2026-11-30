-- Prove2me | Theorems.hex_b9.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302029_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302029_s1
-- status  : Open
-- author  : @shivm
-- created : 2026-10-28T15:16:23.441586+00:00
-- url     : https://prove2.me/theorems/b9e51470-159b-49db-8c2e-cf79617e6fb6
-- title:
--   Hlawka collision chart 302030, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[65/16,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302029_s1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((603/1250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(603/1250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(1411/6250 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(1411/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2509/4000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2509/4000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((14529/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14529/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(741/50000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(741/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2517/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2517/12500 : ℝ)*X 1 2) := by sorry
