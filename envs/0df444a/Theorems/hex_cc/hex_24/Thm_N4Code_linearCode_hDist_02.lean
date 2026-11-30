-- Prove2me | Theorems.hex_cc.hex_24.Thm_N4Code_linearCode_hDist_02
-- name    : N4Code.linearCode_hDist_02
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:13.963974+00:00
-- url     : https://prove2.me/theorems/cc245f61-ae3f-4c55-8038-439b741d9a6f
-- title:
--   N4 Code: linear Code h Dist 02
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 1,3 (d02 = a+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L64-L80
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L64-L80

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_02 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨0, by decide⟩) (row (linearCode a b c) ⟨2, by decide⟩) = a + c := by sorry
