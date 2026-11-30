-- Prove2me | Theorems.hex_ae.hex_21.Thm_N4Code_n3_caseB_col7_reduce
-- name    : N4Code.n3_caseB_col7_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:45.623386+00:00
-- url     : https://prove2.me/theorems/ae214a79-d8a2-52ec-ad30-231da50f5ecc
-- title:
--   N4 Code: n3 case B col7 reduce
-- statement:
--   The N4 Code construction uses the n3 case B col7 reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1291-L1354
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1291-L1354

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

theorem N4Code.n3_caseB_col7_reduce (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h7 : 0 < count C 7) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin 3, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by sorry
