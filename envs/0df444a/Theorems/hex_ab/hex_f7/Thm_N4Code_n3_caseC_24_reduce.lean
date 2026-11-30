-- Prove2me | Theorems.hex_ab.hex_f7.Thm_N4Code_n3_caseC_24_reduce
-- name    : N4Code.n3_caseC_24_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:31.900052+00:00
-- url     : https://prove2.me/theorems/abf777e7-ac5b-4554-b907-e65be1ec4c5c
-- title:
--   N4 Code: n3 case C 24 reduce
-- statement:
--   The N4 Code construction uses the n3 case C 24 reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2148-L2177
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2148-L2177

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

theorem N4Code.n3_caseC_24_reduce (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h7z : count C 7 = 0)
    (h2 : 0 < count C 2) (h4 : 0 < count C 4) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 2 ∧ count Ct 7 = 0 ∧
      (∀ t : Fin 3, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by sorry
