-- Prove2me | Theorems.hex_b0.hex_14.Thm_N4Code_strict_better_col1_col6_to_col3
-- name    : N4Code.strict_better_col1_col6_to_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:11.264235+00:00
-- url     : https://prove2.me/theorems/b014af13-6311-5c24-b889-63cae4f4c0ee
-- title:
--   N4 Code: strict better col1 col6 to col3
-- statement:
--   The N4 Code construction uses the strict better col1 col6 to col3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1728-L1780
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1728-L1780

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.strict_better_col1_col6_to_col3 {n : ℕ} (hn2 : 2 ≤ n) (C : Code n) (t : Fin n)
    (ht : C t = col1) (hall : ∀ u : Fin n, u ≠ t → C u = col6) :
    ∃ D : Code n, UniversalStrictBetter D C := by sorry
