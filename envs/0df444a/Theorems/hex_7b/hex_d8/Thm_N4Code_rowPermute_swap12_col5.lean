-- Prove2me | Theorems.hex_7b.hex_d8.Thm_N4Code_rowPermute_swap12_col5
-- name    : N4Code.rowPermute_swap12_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:19:40.058433+00:00
-- url     : https://prove2.me/theorems/7bd89eab-9771-4492-8630-6f1b623b0991
-- title:
--   N4 Code: row Permute swap12 col5
-- statement:
--   `swap12` sends a type-5 column to a type-3 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L910-L910
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L910-L910

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap12_col5 : rowPermute swap12 col5 = col3 := by sorry
