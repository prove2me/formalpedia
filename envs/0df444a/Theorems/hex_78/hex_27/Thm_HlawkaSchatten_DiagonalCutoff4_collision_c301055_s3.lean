-- Prove2me | Theorems.hex_78.hex_27.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301055_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301055_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:32:26.999371+00:00
-- url     : https://prove2.me/theorems/78278a45-918c-4655-86ce-034d8d919914
-- title:
--   Hlawka collision chart 301056, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301055_s3 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((18143/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18143/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(45281/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(45281/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(88599/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(88599/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((43369/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(43369/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1719/2000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1719/2000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(84781/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(84781/100000 : ℝ)*X 1 2) := by sorry
