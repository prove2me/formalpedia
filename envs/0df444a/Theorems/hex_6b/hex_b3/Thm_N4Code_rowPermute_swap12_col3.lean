-- Prove2me | Theorems.hex_6b.hex_b3.Thm_N4Code_rowPermute_swap12_col3
-- name    : N4Code.rowPermute_swap12_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:19:57.354883+00:00
-- url     : https://prove2.me/theorems/6bb32d77-2742-4786-b282-d444bdedd400
-- title:
--   N4 Code: row Permute swap12 col3
-- statement:
--   `swap12` sends a type-3 column to a type-5 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L914-L914
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L914-L914

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap12_col3 : rowPermute swap12 col3 = col5 := by sorry
