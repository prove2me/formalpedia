-- Prove2me | Theorems.hex_4a.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c319083_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c319083_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:34:31.908984+00:00
-- url     : https://prove2.me/theorems/4a636521-ed4f-4aa9-af38-c33b9eef9e45
-- title:
--   Hlawka collision chart 319084, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[79/16,5]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c319083_s1 (p : ℝ) (hpa : (79/16 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((4039/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4039/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((31723/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(31723/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(35173/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(35173/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6031/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6031/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((24721/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(24721/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(12789/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(12789/50000 : ℝ)*X 1 2) := by sorry
