-- Prove2me | Theorems.hex_c4.hex_d1.Thm_N4Code_linY1_Y4_disjoint
-- name    : N4Code.linY1_Y4_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:34.925728+00:00
-- url     : https://prove2.me/theorems/c4d1591c-dde1-567d-8059-0ed545ef85a3
-- title:
--   N4 Code: lin Y1 Y4 disjoint
-- statement:
--   The N4 Code construction uses the lin Y1 Y4 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L921-L923
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L921-L923

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY1_Y4_disjoint {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∧ linY4 C t y) := by sorry
