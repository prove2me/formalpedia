-- Prove2me | Theorems.hex_60.hex_45.Thm_N4Code_linY5_false_weights
-- name    : N4Code.linY5_false_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:22.400435+00:00
-- url     : https://prove2.me/theorems/6045584f-d272-4f43-9b24-efa0fb17cdba
-- title:
--   N4 Code: lin Y5 false weights
-- statement:
--   The weight form of Y5 with `y t = false` (eq. cli6, only-if direction):
--   `w5 = d − m`, `w6 = m − w3`, and the two range bounds on `w3`, where
--   `m = (n3+n6−1)/2` (here `hm : n3 + n6 = 2*m + 1`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2086-L2184
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2086-L2184

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_false_weights {n3 n5 n6 d m : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hpar : Even (n5 + n6)) (hm : n3 + n6 = 2 * m + 1)
    (hy : linY5 (linearCode n3 n5 n6) t y)
    (hd : dCode (linearCode n3 n5 n6) y = d) :
    w_i (linearCode n3 n5 n6) 5 y = d - m ∧
      w_i (linearCode n3 n5 n6) 6 y = m - w_i (linearCode n3 n5 n6) 3 y ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2 := by sorry
