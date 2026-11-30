-- Prove2me | Theorems.hex_b7.hex_11.Thm_N4Code_rowPermute_swap12_col1
-- name    : N4Code.rowPermute_swap12_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:42:06.736822+00:00
-- url     : https://prove2.me/theorems/b711ce2e-8135-4b21-9e63-8c76084944a2
-- title:
--   N4 Code: row Permute swap12 col1
-- statement:
--   `swap12` fixes a type-1 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L922-L922
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L922-L922

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap12_col1 : rowPermute swap12 col1 = col1 := by sorry
