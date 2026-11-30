-- Prove2me | Theorems.hex_6e.hex_e7.Thm_N4Code_rowSwap23_col5
-- name    : N4Code.rowSwap23_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:16.028304+00:00
-- url     : https://prove2.me/theorems/6ee768a2-a1ae-557a-a0fb-af184b69dd08
-- title:
--   N4 Code: row Swap23 col5
-- statement:
--   The row permutation swapping rows 2 and 3 (Fin indices 1 and 2) swaps
--   column types 5 and 6 and fixes type 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6111-L6115
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6111-L6115

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowSwap23_col5 :
    rowPermute (Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩) col5 = col6 := by sorry
