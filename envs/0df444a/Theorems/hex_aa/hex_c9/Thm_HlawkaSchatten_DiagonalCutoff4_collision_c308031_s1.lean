-- Prove2me | Theorems.hex_aa.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308031_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308031_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:21:11.248987+00:00
-- url     : https://prove2.me/theorems/aac978fd-df08-44ed-8473-449a0428efe5
-- title:
--   Hlawka collision chart 308032, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[17/4,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308031_s1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((20457/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20457/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(38417/50000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(38417/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91459/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91459/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((32591/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(32591/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(17019/50000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(17019/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73427/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(73427/100000 : ℝ)*X 1 2) := by sorry
