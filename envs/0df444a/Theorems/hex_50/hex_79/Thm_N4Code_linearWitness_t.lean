-- Prove2me | Theorems.hex_50.hex_79.Thm_N4Code_linearWitness_t
-- name    : N4Code.linearWitness_t
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:14.60909+00:00
-- url     : https://prove2.me/theorems/507959d2-8bb5-4c67-b702-5764af71df11
-- title:
--   N4 Code: linear Witness t
-- statement:
--   The witness has bit 1 at the first (type-3) column when a ≥ 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3257-L3261
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3257-L3261

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearWitness_t {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n3) :
    linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c ⟨0, by omega⟩ = true := by sorry
