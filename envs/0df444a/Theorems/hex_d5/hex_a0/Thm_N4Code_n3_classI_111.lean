-- Prove2me | Theorems.hex_d5.hex_a0.Thm_N4Code_n3_classI_111
-- name    : N4Code.n3_classI_111
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:04.15148+00:00
-- url     : https://prove2.me/theorems/d5a0b503-94d4-4cae-a9b8-6e57861d0344
-- title:
--   N4 Code: n3 class I 111
-- statement:
--   The N4 Code construction uses the n3 class I 111 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1651-L1657
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1651-L1657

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

theorem N4Code.n3_classI_111 (C : Code 3) (h1 : count C 1 = 3) (h3 : count C 3 = 0)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) : ClassI C := by sorry
