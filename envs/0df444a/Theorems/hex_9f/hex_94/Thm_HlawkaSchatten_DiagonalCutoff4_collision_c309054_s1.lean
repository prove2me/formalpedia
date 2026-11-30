-- Prove2me | Theorems.hex_9f.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309054_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309054_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:41:05.928364+00:00
-- url     : https://prove2.me/theorems/9f94a7be-abd7-4fce-a338-7f7e8e79970d
-- title:
--   Hlawka collision chart 309055, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309054_s1 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((87879/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(87879/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(22599/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(22599/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-80289/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-80289/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((18249/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18249/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(77471/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(77471/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-64251/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-64251/100000 : ℝ)*X 1 2) := by sorry
