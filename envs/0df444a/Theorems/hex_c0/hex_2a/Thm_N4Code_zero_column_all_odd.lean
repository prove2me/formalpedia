-- Prove2me | Theorems.hex_c0.hex_2a.Thm_N4Code_zero_column_all_odd
-- name    : N4Code.zero_column_all_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:41.807972+00:00
-- url     : https://prove2.me/theorems/c02a774f-5316-591f-9180-04c11621dc51
-- title:
--   N4 Code: zero column all odd
-- statement:
--   The N4 Code construction uses the zero column all odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9558-L9738
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9558-L9738

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.zero_column_all_odd {n : ℕ} {D : Code n} (hlin : IsLinear D) (h1 : count D 0 = 1)
    (t : Fin n) (ht : D t = col0)
    (hC0 : ∃ C0 : Code n, Equivalent D C0 ∧ count C0 0 + count C0 5 + count C0 6 = n ∧
      Odd (count C0 5) ∧ Odd (count C0 6)) :
    ∃ D' : Code n, IsLinear D' ∧ count D' 0 = 0 ∧ UniversalEqual D' D ∧
      (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6)) := by sorry
