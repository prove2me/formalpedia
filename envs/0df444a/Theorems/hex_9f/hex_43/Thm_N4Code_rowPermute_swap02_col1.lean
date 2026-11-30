-- Prove2me | Theorems.hex_9f.hex_43.Thm_N4Code_rowPermute_swap02_col1
-- name    : N4Code.rowPermute_swap02_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:34:44.931917+00:00
-- url     : https://prove2.me/theorems/9f43ae4d-e7f3-45ee-beff-7611d759c2b9
-- title:
--   N4 Code: row Permute swap02 col1
-- statement:
--   `swap02` fixes the type-1 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3348-L3348
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3348-L3348

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap02_col1 : rowPermute swap02 col1 = col1 := by sorry
