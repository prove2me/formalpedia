-- Prove2me | Theorems.hex_70.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_cover_m1_s04
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_cover_m1_s04
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T11:29:28.148158+00:00
-- url     : https://prove2.me/theorems/705bb1a5-7d29-4a73-9146-907dd8dfa8b8
-- title:
--   Hlawka repeated-coordinate symmetry cover 1, sign pattern 4
-- statement:
--   On the exponent interval $[4,33/8]$, no normalized ordered chart has the displayed signs and dominant-coordinate pattern [0, 0, 1]. All eight orders of the two remaining coordinates are covered. The exact parameters and sign matrix are specified in the formal statement.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_cover_m1_s04 (p : ℝ) (hpa : (4:ℝ) ≤ p) (hpb : p ≤ (33/8:ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X orders ![![true, true, true], ![false, false, false], ![true, false, false]])
    (hm0 : orders 0 0=0) (hm1 : orders 1 0=0) (hm2 : orders 2 0=1) : False := by sorry
