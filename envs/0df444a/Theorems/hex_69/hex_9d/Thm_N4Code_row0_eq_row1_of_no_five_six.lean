-- Prove2me | Theorems.hex_69.hex_9d.Thm_N4Code_row0_eq_row1_of_no_five_six
-- name    : N4Code.row0_eq_row1_of_no_five_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:14:36.419579+00:00
-- url     : https://prove2.me/theorems/699da93e-e4bb-47a3-816a-b2467e747733
-- title:
--   N4 Code: row0 eq row1 of no five six
-- statement:
--   With no type-5 or type-6 columns, rows 0 and 1 coincide (types 1 and 3
--   have no bit-1); `DistinctRows` rules this out.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3536-L3550
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3536-L3550

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.row0_eq_row1_of_no_five_six {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) :
    row0 C = row1 C := by sorry
