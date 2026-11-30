-- Prove2me | Theorems.hex_99.hex_38.Thm_HlawkaSchatten_DiagonalCutoff4_real_cover_g012
-- name    : HlawkaSchatten.DiagonalCutoff4.real_cover_g012
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:53:58.192817+00:00
-- url     : https://prove2.me/theorems/99383f38-4321-4457-9039-5ef692d2271b
-- title:
--   Sharp diagonal Hlawka real-three interval cover 13
-- statement:
--   The sharp cyclic constant satisfies the Hlawka inequality in real dimension three for every real p in [4343/1024,4375/1024].
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.real_cover_g012 (p : ℝ) (hpa : (4343/1024 : ℝ) ≤ p) (hpb : p ≤ (4375/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
