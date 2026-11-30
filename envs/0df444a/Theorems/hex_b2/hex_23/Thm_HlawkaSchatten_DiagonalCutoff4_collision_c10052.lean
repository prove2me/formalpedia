-- Prove2me | Theorems.hex_b2.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10052
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10052
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:19:38.408052+00:00
-- url     : https://prove2.me/theorems/b223c600-4799-4c72-9b3c-f8d352f20ecd
-- title:
--   Hlawka ordered sign chart 53 excluded
-- statement:
--   For real exponents in $[4,129/32]$, the normalized ordered chart displayed formally is impossible.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10052 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]]) : False := by sorry
