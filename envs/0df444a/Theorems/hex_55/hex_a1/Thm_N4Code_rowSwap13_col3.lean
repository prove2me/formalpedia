-- Prove2me | Theorems.hex_55.hex_a1.Thm_N4Code_rowSwap13_col3
-- name    : N4Code.rowSwap13_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:23.31964+00:00
-- url     : https://prove2.me/theorems/55a12e8f-a386-5654-bfc5-6dfc8ce0552e
-- title:
--   N4 Code: row Swap13 col3
-- statement:
--   The row permutation swapping rows 1 and 3 (Fin indices 0 and 2) swaps
--   column types 3 and 6 and fixes type 5.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6261-L6265
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6261-L6265

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowSwap13_col3 :
    rowPermute (Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩) col3 = col6 := by sorry
