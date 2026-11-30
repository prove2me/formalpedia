-- Prove2me | Theorems.hex_68.hex_cd.Thm_N4Code_n3_classify_caseC_17
-- name    : N4Code.n3_classify_caseC_17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:20.329684+00:00
-- url     : https://prove2.me/theorems/68cd9bfc-cd5b-5420-a0a6-90dbbfe2b7cb
-- title:
--   N4 Code: n3 classify case C 17
-- statement:
--   Strong core Case-C n = 3 branch.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1878-L1921
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1878-L1921

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n3_classify_caseC_17 (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1pos : 0 < count C 1) (h7pos : 0 < count C 7) :
    InSet3 C ∨ StrictBetter3 C := by sorry
