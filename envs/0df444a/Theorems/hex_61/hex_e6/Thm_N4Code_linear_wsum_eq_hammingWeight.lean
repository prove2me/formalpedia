-- Prove2me | Theorems.hex_61.hex_e6.Thm_N4Code_linear_wsum_eq_hammingWeight
-- name    : N4Code.linear_wsum_eq_hammingWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:54.930449+00:00
-- url     : https://prove2.me/theorems/61e6be43-6960-50b9-ae44-ac3283fd82ed
-- title:
--   N4 Code: linear wsum eq hamming Weight
-- statement:
--   `w3 + w5 + w6 = hammingWeight y` for a linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L392-L397
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L392-L397

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_wsum_eq_hammingWeight {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
        w_i (linearCode n3 n5 n6) 6 y = hammingWeight y := by sorry
