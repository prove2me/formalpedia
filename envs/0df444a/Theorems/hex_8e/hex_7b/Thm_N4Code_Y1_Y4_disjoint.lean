-- Prove2me | Theorems.hex_8e.hex_7b.Thm_N4Code_Y1_Y4_disjoint
-- name    : N4Code.Y1_Y4_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:04:26.64302+00:00
-- url     : https://prove2.me/theorems/8e7b8012-7ad7-5a04-8618-1ef3567091c3
-- title:
--   N4 Code: Y1 Y4 disjoint
-- statement:
--   The N4 Code construction uses the Y1 Y4 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Compare.lean#L420-L428
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Compare.lean#L420-L428

import Definitions.hex_39.hex_72.Def_N4Code_Comparison
import Mathlib.Tactic.FieldSimp
import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
set_option autoImplicit true
open N4Code

theorem N4Code.Y1_Y4_disjoint {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (Y1 C t y ∧ Y4 C t y) := by sorry
