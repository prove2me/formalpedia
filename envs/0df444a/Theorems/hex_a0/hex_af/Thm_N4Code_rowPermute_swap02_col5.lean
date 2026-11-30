-- Prove2me | Theorems.hex_a0.hex_af.Thm_N4Code_rowPermute_swap02_col5
-- name    : N4Code.rowPermute_swap02_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:16:45.435166+00:00
-- url     : https://prove2.me/theorems/a0af7fd4-0997-4286-9a88-0ce692b29958
-- title:
--   N4 Code: row Permute swap02 col5
-- statement:
--   `swap02` fixes the type-5 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3352-L3352
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3352-L3352

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap02_col5 : rowPermute swap02 col5 = col5 := by sorry
