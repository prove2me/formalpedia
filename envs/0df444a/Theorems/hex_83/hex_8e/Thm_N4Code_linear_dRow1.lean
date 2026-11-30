-- Prove2me | Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
-- name    : N4Code.linear_dRow1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:31.508777+00:00
-- url     : https://prove2.me/theorems/838ed62d-a407-5758-a203-644a16ec53e1
-- title:
--   N4 Code: linear d Row1
-- statement:
--   `d_{row 2}` of a linear code: `w3 + (n5 − w5) + (n6 − w6)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L354-L363
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L354-L363

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_dRow1 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y =
      w_i (linearCode n3 n5 n6) 3 y +
        (n5 - w_i (linearCode n3 n5 n6) 5 y) +
          (n6 - w_i (linearCode n3 n5 n6) 6 y) := by sorry
