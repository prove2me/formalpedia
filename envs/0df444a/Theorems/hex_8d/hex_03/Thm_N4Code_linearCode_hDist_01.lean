-- Prove2me | Theorems.hex_8d.hex_03.Thm_N4Code_linearCode_hDist_01
-- name    : N4Code.linearCode_hDist_01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:07.714309+00:00
-- url     : https://prove2.me/theorems/8d03c060-4d63-4262-8fdb-f8cc7b113100
-- title:
--   N4 Code: linear Code h Dist 01
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 1,2 (d01 = b+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L44-L60
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L44-L60

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_01 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨0, by decide⟩) (row (linearCode a b c) ⟨1, by decide⟩) = b + c := by sorry
