-- Prove2me | Theorems.hex_7c.hex_7e.Thm_N4Code_linear_dRow_eq
-- name    : N4Code.linear_dRow_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:18.097148+00:00
-- url     : https://prove2.me/theorems/7c7ebc69-46df-5d82-a132-e3eba126573e
-- title:
--   N4 Code: linear d Row eq
-- statement:
--   The four row distances of a linear code, in terms of `w3,w5,w6`
--   (paper eq. d, §5).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L282-L338
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L282-L338

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_dRow_eq {n3 n5 n6 : ℕ} (j : Fin 4) (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) j y =
      (if (3).testBit (3 - j.val) then n3 - w_i (linearCode n3 n5 n6) 3 y
        else w_i (linearCode n3 n5 n6) 3 y) +
      (if (5).testBit (3 - j.val) then n5 - w_i (linearCode n3 n5 n6) 5 y
        else w_i (linearCode n3 n5 n6) 5 y) +
      (if (6).testBit (3 - j.val) then n6 - w_i (linearCode n3 n5 n6) 6 y
        else w_i (linearCode n3 n5 n6) 6 y) := by sorry
