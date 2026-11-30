-- Prove2me | Theorems.hex_4b.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1737
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1737
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:53:41.316474+00:00
-- url     : https://prove2.me/theorems/4b532e44-a05a-4427-a6d0-cf0f7959b893
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 5551/1024 ≤ p ≤ 5567/1024
-- statement:
--   For every real p in [5551/1024,5567/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1737 (p : ℝ) (hpa : (5551/1024 : ℝ) ≤ p) (hpb : p ≤ (5567/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
