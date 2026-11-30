-- Prove2me | Theorems.hex_da.hex_ee.Thm_N4Code_pairwiseMax_ge_all
-- name    : N4Code.pairwiseMax_ge_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:55.887157+00:00
-- url     : https://prove2.me/theorems/daee8893-3d1d-4f96-beff-50cd88785457
-- title:
--   N4 Code: pairwise Max ge all
-- statement:
--   `pairwiseMax` is at least every distance between two distinct rows.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L303-L305
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L303-L305

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMax_ge_all {n : ℕ} (C : Code n) {i j : Fin 4} (hij : i ≠ j) :
    hammingDist (row C i) (row C j) ≤ pairwiseMax C := by sorry
