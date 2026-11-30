-- Prove2me | Theorems.hex_a0.hex_02.Thm_N4Code_n3_classify_columns17
-- name    : N4Code.n3_classify_columns17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:32.34542+00:00
-- url     : https://prove2.me/theorems/a002601d-a07a-5cea-b9a3-7273cd6f1433
-- title:
--   N4 Code: n3 classify columns17
-- statement:
--   Strong n = 3 columns-in-{1..7} classification.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2180-L2228
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2180-L2228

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

theorem N4Code.n3_classify_columns17 (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    InSet3 C ∨ StrictBetter3 C := by sorry
