-- Prove2me | Theorems.hex_bd.hex_89.Thm_N4Code_classI_replace_col3_is_classII
-- name    : N4Code.classI_replace_col3_is_classII
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:20.638168+00:00
-- url     : https://prove2.me/theorems/bd89f4e3-f4d7-4c68-910e-8187f97944d9
-- title:
--   N4 Code: class I replace col3 is class II
-- statement:
--   The N4 Code construction uses the class I replace col3 is class II property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1851-L1906
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1851-L1906

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_replace_col3_is_classII {n : ℕ} (C : Code n) (t : Fin n) (h : ClassI C)
    (hge3 : 3 ≤ count C 1) (ht : C t = col1) :
    ClassII (replaceColumn C t col3) := by sorry
