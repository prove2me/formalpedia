-- Prove2me | Theorems.hex_a5.hex_2d.Thm_N4Code_linearCode_hDist_13
-- name    : N4Code.linearCode_hDist_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:19.928813+00:00
-- url     : https://prove2.me/theorems/a52daee0-163b-522a-b714-4da989d79739
-- title:
--   N4 Code: linear Code h Dist 13
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 2,4 (d13 = a+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L124-L140
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L124-L140

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_13 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨1, by decide⟩) (row (linearCode a b c) ⟨3, by decide⟩) = a + c := by sorry
