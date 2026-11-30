-- Prove2me | Theorems.hex_9f.hex_61.Thm_N4Code_classI_count1_not_optimal
-- name    : N4Code.classI_count1_not_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:12.974912+00:00
-- url     : https://prove2.me/theorems/9f61f708-ed3a-4204-ba67-fc21bea568af
-- title:
--   N4 Code: class I count1 not optimal
-- statement:
--   The N4 Code construction uses the class I count1 not optimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1786-L1833
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1786-L1833

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_count1_not_optimal {n : ℕ} (hn : n > 3) {C : Code n}
    (h : ClassI C) (h1 : count C 1 = 1) :
    ∃ D : Code n, UniversalStrictBetter D C := by sorry
