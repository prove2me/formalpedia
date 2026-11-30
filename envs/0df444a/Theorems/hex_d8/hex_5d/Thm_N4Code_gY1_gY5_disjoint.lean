-- Prove2me | Theorems.hex_d8.hex_5d.Thm_N4Code_gY1_gY5_disjoint
-- name    : N4Code.gY1_gY5_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:56.517539+00:00
-- url     : https://prove2.me/theorems/d85d06ba-e259-408b-a2fc-e60f89d1dcbc
-- title:
--   N4 Code: g Y1 g Y5 disjoint
-- statement:
--   The N4 Code construction uses the g Y1 g Y5 disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L609-L617
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L609-L617

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.gY1_gY5_disjoint {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) :
    ¬ (gY1 dO dP t y ∧ gY5 dO dP t y) := by sorry
