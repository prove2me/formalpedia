-- Prove2me | Theorems.hex_54.hex_ce.Thm_N4Code_strict_better_col1_col5_to_col3
-- name    : N4Code.strict_better_col1_col5_to_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:13.003326+00:00
-- url     : https://prove2.me/theorems/54ce077a-5e11-487e-8316-8055959f6ca5
-- title:
--   N4 Code: strict better col1 col5 to col3
-- statement:
--   The N4 Code construction uses the strict better col1 col5 to col3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1668-L1720
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1668-L1720

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.strict_better_col1_col5_to_col3 {n : ℕ} (hn2 : 2 ≤ n) (C : Code n) (t : Fin n)
    (ht : C t = col1) (hall : ∀ u : Fin n, u ≠ t → C u = col5) :
    ∃ D : Code n, UniversalStrictBetter D C := by sorry
