-- Prove2me | Theorems.hex_88.hex_88.Thm_N4Code_rowPermute_swap02_flip_col3
-- name    : N4Code.rowPermute_swap02_flip_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:16:59.01653+00:00
-- url     : https://prove2.me/theorems/88884130-9f49-45de-ae20-294d809f6d85
-- title:
--   N4 Code: row Permute swap02 flip col3
-- statement:
--   `swap02` sends the flipped type-3 column to type 6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3356-L3356
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3356-L3356

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.rowPermute_swap02_flip_col3 : rowPermute swap02 (flipCol col3) = col6 := by sorry
