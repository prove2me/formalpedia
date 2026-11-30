-- Prove2me | Theorems.hex_b5.hex_a5.Thm_N4Code_linearCode_hDist_03
-- name    : N4Code.linearCode_hDist_03
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:17.058847+00:00
-- url     : https://prove2.me/theorems/b5a5e6f3-5eff-487a-94f2-0d7eac7d20d4
-- title:
--   N4 Code: linear Code h Dist 03
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 1,4 (d03 = a+b).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L84-L100
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L84-L100

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_03 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨0, by decide⟩) (row (linearCode a b c) ⟨3, by decide⟩) = a + b := by sorry
