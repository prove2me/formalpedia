-- Prove2me | Theorems.hex_a6.hex_44.Thm_N4Code_classI_descend_one
-- name    : N4Code.classI_descend_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:20.591965+00:00
-- url     : https://prove2.me/theorems/a6442ec7-3eab-4082-a748-c29318b759cc
-- title:
--   N4 Code: class I descend one
-- statement:
--   The N4 Code construction uses the class I descend one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1912-L2075
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1912-L2075

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_descend_one {n : ℕ} (_hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C) (hge3 : 3 ≤ count C 1) :
    ∃ C2 : Code n, ClassI C2 ∧ count C2 1 = count C 1 - 2 ∧ UniversalBetter C2 C := by sorry
