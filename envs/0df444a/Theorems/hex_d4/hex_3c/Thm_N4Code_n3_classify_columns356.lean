-- Prove2me | Theorems.hex_d4.hex_3c.Thm_N4Code_n3_classify_columns356
-- name    : N4Code.n3_classify_columns356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:36.30572+00:00
-- url     : https://prove2.me/theorems/d43cef77-8595-550d-bad2-a58925a41a4a
-- title:
--   N4 Code: n3 classify columns356
-- statement:
--   Strong Case-A n = 3 branch.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1107-L1145
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1107-L1145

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

theorem N4Code.n3_classify_columns356 (C : Code 3)
    (hcols : ∀ t : Fin 3, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    InSet3 C ∨ StrictBetter3 C := by sorry
