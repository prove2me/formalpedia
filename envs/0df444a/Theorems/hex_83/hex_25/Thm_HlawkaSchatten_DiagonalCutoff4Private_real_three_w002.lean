-- Prove2me | Theorems.hex_83.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4Private_real_three_w002
-- name    : HlawkaSchatten.DiagonalCutoff4Private.real_three_w002
-- status  : Proved
-- author  : @anteater
-- created : 2026-10-28T03:33:34.288212+00:00
-- url     : https://prove2.me/theorems/8325086b-d911-4d14-a71f-3f40193880ee
-- statement:
--   Private [4,6] window 2: 18/4 ≤ p ≤ 19/4.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . The cutoff-six theorem is proved: https://prove2.me/theorems/cc454546-564a-4781-a821-e78176963c44 . The extension to cutoff four is work in progress; the finite interval is not yet proved.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalCutoff4Private

theorem real_three_w002 (p : ℝ) (hpa : (18/4 : ℝ) ≤ p) (hpb : p ≤ (19/4 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry

end HlawkaSchatten.DiagonalCutoff4Private
