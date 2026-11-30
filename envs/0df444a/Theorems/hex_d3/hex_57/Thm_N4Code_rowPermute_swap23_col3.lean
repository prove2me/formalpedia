-- Prove2me | Theorems.hex_d3.hex_57.Thm_N4Code_rowPermute_swap23_col3
-- name    : N4Code.rowPermute_swap23_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:27.03052+00:00
-- url     : https://prove2.me/theorems/d357d0e6-ddb1-57ee-8245-dbd083fca4fa
-- title:
--   N4 Code: row Permute swap23 col3
-- statement:
--   Swapping rows 2 and 3 fixes `col3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8103-L8105
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8103-L8105

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowPermute_swap23_col3 :
    rowPermute (Equiv.swap (2 : Fin 4) (3 : Fin 4)) col3 = col3 := by sorry
