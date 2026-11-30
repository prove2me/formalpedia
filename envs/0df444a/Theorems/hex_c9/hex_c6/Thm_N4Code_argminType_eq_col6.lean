-- Prove2me | Theorems.hex_c9.hex_c6.Thm_N4Code_argminType_eq_col6
-- name    : N4Code.argminType_eq_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:40:15.293238+00:00
-- url     : https://prove2.me/theorems/c9c61c6e-523a-5416-9e75-2e7cfa537d29
-- title:
--   N4 Code: argmin Type eq col6
-- statement:
--   When type 6 is the strict minimizer, `argminType` picks `col6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L899-L902
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L899-L902

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.argminType_eq_col6 {n : ℕ} (C : Code n)
    (h : ¬ (count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6)) (h6 : ¬ count C 5 ≤ count C 6) :
    argminType C = col6 := by sorry
