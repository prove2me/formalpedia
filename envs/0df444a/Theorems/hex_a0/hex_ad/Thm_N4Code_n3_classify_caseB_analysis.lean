-- Prove2me | Theorems.hex_a0.hex_ad.Thm_N4Code_n3_classify_caseB_analysis
-- name    : N4Code.n3_classify_caseB_analysis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:13.457322+00:00
-- url     : https://prove2.me/theorems/a0ad9add-6a47-4901-897e-e38f79454327
-- title:
--   N4 Code: n3 classify case B analysis
-- statement:
--   Strong Case-B n = 3 branch.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1726-L1796
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1726-L1796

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

theorem N4Code.n3_classify_caseB_analysis (C : Code 3)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h1pos : 0 < count C 1) :
    InSet3 C ∨ StrictBetter3 C := by sorry
