-- Prove2me | Theorems.hex_ae.hex_ed.Thm_N4Code_linear_count_words_false
-- name    : N4Code.linear_count_words_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:35.425563+00:00
-- url     : https://prove2.me/theorems/aeed59f8-7071-4bf2-b476-386672a115df
-- title:
--   N4 Code: linear count words false
-- statement:
--   Counting words with `y t0 = false` and prescribed weights (eq. cli6):
--   since the first type-3 column contributes bit 0, the type-3 choices are among
--   the remaining `n3 - 1` columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2584-L2862
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2584-L2862

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_count_words_false (n3 n5 n6 k3 k5 k6 : ℕ) (hn3 : 0 < n3) :
    (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = false ∧
      w_i (linearCode n3 n5 n6) 3 y = k3 ∧
      w_i (linearCode n3 n5 n6) 5 y = k5 ∧
      w_i (linearCode n3 n5 n6) 6 y = k6).card =
    Nat.choose (n3 - 1) k3 * Nat.choose n5 k5 * Nat.choose n6 k6 := by sorry
