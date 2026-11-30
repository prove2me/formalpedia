-- Prove2me | Theorems.hex_97.hex_eb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310080_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c310080_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:59:29.764987+00:00
-- url     : https://prove2.me/theorems/97eb5585-c976-46b0-ad97-837605148d5a
-- title:
--   Hlawka collision chart 310081, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[35/8,71/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c310080_s1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((41299/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(41299/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((56733/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(56733/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(17709/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(17709/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((14737/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14737/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((15873/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(15873/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13187/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13187/20000 : ℝ)*X 1 2) := by sorry
