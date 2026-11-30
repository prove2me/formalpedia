-- Prove2me | Theorems.hex_d0.hex_66.Thm_N4Code_isLinear_linCode_of_two_pos
-- name    : N4Code.isLinear_linCode_of_two_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:06:33.406273+00:00
-- url     : https://prove2.me/theorems/d066b6a3-ea64-471e-b84f-bc471948b513
-- title:
--   N4 Code: is Linear lin Code of two pos
-- statement:
--   `linCode a b c hsum` is linear when at least two of the counts are
--   positive.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L745-L769
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L745-L769

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.isLinear_linCode_of_two_pos {n a b c : ℕ} (hsum : a + b + c = n)
    (hpos : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c)) :
    IsLinear (linCode a b c hsum) := by sorry
