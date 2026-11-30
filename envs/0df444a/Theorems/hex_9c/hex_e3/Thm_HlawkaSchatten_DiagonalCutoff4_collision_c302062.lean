-- Prove2me | Theorems.hex_9c.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302062
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:24:00.521983+00:00
-- url     : https://prove2.me/theorems/9ce3a65a-0e4e-4131-ad29-ac5d316016d4
-- title:
--   Hlawka ordered sign chart 292063 excluded
-- statement:
--   For real exponents in $[65/16,131/32]$, the normalized ordered chart displayed formally is impossible.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302062 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]]) : False := by sorry
