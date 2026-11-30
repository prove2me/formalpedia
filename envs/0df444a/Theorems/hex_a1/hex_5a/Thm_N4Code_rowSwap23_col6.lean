-- Prove2me | Theorems.hex_a1.hex_5a.Thm_N4Code_rowSwap23_col6
-- name    : N4Code.rowSwap23_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:18.694583+00:00
-- url     : https://prove2.me/theorems/a15a36d9-e4a2-5f3c-8174-75d5890ea279
-- title:
--   N4 Code: row Swap23 col6
-- statement:
--   The N4 Code construction uses the row Swap23 col6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6117-L6121
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6117-L6121

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.rowSwap23_col6 :
    rowPermute (Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩) col6 = col5 := by sorry
