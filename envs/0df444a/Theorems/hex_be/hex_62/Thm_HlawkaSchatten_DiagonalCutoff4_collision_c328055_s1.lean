-- Prove2me | Theorems.hex_be.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328055_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c328055_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:00:46.396799+00:00
-- url     : https://prove2.me/theorems/be62cbb2-15c3-4f31-b80e-cc8e83e54a99
-- title:
--   Hlawka collision chart 328056, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[91/16,93/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c328055_s1 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((7889/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7889/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(60131/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(60131/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(61091/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(61091/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((759/2500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(759/2500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31089/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31089/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15019/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(15019/50000 : ℝ)*X 1 2) := by sorry
