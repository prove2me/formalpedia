-- Prove2me | Theorems.hex_ca.hex_fe.Thm_N4Code_linY3_true_implies_2w3_le_n3
-- name    : N4Code.linY3_true_implies_2w3_le_n3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:01.282719+00:00
-- url     : https://prove2.me/theorems/cafecfdb-e051-5593-b650-d9ffb58c2b4b
-- title:
--   N4 Code: lin Y3 true implies 2w3 le n3
-- statement:
--   Y3 with `y t = true` forces 2·w3 ≤ n3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3013-L3024
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3013-L3024

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_true_implies_2w3_le_n3 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    2 * w_i (linearCode n3 n5 n6) 3 y ≤ n3 := by sorry
