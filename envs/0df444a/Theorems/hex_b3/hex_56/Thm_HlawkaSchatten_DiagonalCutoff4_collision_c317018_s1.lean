-- Prove2me | Theorems.hex_b3.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c317018_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c317018_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:21:29.80699+00:00
-- url     : https://prove2.me/theorems/b3564625-6934-45af-a6dd-7f13162b8a93
-- title:
--   Hlawka collision chart 317019, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[77/16,79/16]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c317018_s1 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (79/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![false, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((1699/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1699/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(53943/100000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(53943/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-69683/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-69683/100000 : ℝ)*X 1 2)) : False := by sorry
