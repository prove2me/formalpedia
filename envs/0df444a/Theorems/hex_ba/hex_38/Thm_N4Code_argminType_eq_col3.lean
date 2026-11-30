-- Prove2me | Theorems.hex_ba.hex_38.Thm_N4Code_argminType_eq_col3
-- name    : N4Code.argminType_eq_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:39:54.187748+00:00
-- url     : https://prove2.me/theorems/ba386acc-95e8-5225-ba4c-5f965b5f4b57
-- title:
--   N4 Code: argmin Type eq col3
-- statement:
--   When type 3 is a minimizer, `argminType` picks `col3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L888-L890
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L888-L890

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.argminType_eq_col3 {n : ℕ} (C : Code n)
    (h : count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6) : argminType C = col3 := by sorry
