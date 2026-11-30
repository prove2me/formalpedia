-- Prove2me | Theorems.hex_c5.hex_92.Thm_N4Code_row_of_two_columns
-- name    : N4Code.row_of_two_columns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:26.174402+00:00
-- url     : https://prove2.me/theorems/c5925164-987f-4bea-ac1d-bd9451ea8d76
-- title:
--   N4 Code: row of two columns
-- statement:
--   Row `j` of a code that is `colA` at `t` and `colB` at every other
--   position.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1353-L1360
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1353-L1360

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.row_of_two_columns {n : ℕ} {C : Code n} {t : Fin n} (colA colB : Column)
    (ht : C t = colA) (hall : ∀ u : Fin n, u ≠ t → C u = colB) (j : Fin 4) :
    row C j = fun u => if u = t then colBit j colA else colBit j colB := by sorry
