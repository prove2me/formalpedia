-- Prove2me | Theorems.hex_ba.hex_5a.Thm_N4Code_n3_caseC_2_reduce
-- name    : N4Code.n3_caseC_2_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:32.439774+00:00
-- url     : https://prove2.me/theorems/ba5ac416-7b7e-4a7f-909e-b8aafc3dac53
-- title:
--   N4 Code: n3 case C 2 reduce
-- statement:
--   The N4 Code construction uses the n3 case C 2 reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1988-L2014
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1988-L2014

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

theorem N4Code.n3_caseC_2_reduce (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : 0 < count C 2) (h7 : 0 < count C 7) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧ 0 < count Ct 7 ∧
      (∀ t : Fin 3, 1 ≤ colVal (Ct t) ∧ colVal (Ct t) ≤ 7) := by sorry
