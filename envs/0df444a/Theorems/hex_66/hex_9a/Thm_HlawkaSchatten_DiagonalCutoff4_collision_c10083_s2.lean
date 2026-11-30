-- Prove2me | Theorems.hex_66.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10083_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:37:26.059648+00:00
-- url     : https://prove2.me/theorems/669a7c4f-3365-4f7a-8a94-5d6f782100e3
-- title:
--   Hlawka collision chart 10084, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[4,129/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10083_s2 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((14333/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14333/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((79889/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(79889/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5159/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5159/6250 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((54241/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(54241/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((53427/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(53427/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(30897/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(30897/50000 : ℝ)*X 1 2) := by sorry
