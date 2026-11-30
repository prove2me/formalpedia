-- Prove2me | Theorems.hex_60.hex_12.Thm_N4Code_linY3_true_weights
-- name    : N4Code.linY3_true_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:03.135717+00:00
-- url     : https://prove2.me/theorems/601227c5-5cd1-4e0a-9846-06381769eb95
-- title:
--   N4 Code: lin Y3 true weights
-- statement:
--   The weight form of Y3 for `y t = true` (paper eq. cli7, integer form).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1635-L1723
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1635-L1723

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_true_weights {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (_hpar : Even (n5 + n6))
    (hy : linY3 (linearCode n3 n5 n6) t y)
    (hd : dCode (linearCode n3 n5 n6) y = d) :
    w_i (linearCode n3 n5 n6) 3 y = d - (n5 + n6) / 2 ∧
      w_i (linearCode n3 n5 n6) 6 y = (n5 + n6) / 2 - w_i (linearCode n3 n5 n6) 5 y ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * d - n3 - n6 ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≤ n3 + 2 * n5 + n6 - 2 * d := by sorry
