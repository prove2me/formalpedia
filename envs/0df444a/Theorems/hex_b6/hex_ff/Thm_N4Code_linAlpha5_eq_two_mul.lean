-- Prove2me | Theorems.hex_b6.hex_ff.Thm_N4Code_linAlpha5_eq_two_mul
-- name    : N4Code.linAlpha5_eq_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:01.563624+00:00
-- url     : https://prove2.me/theorems/b6ff80e1-1f96-419a-ada8-fc4dab4e2db6
-- title:
--   N4 Code: lin Alpha5 eq two mul
-- statement:
--   α⁵(d) is twice the number of Y5 witnesses with `y t = false` (eq. cli9).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3870-L3944
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3870-L3944

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha5_eq_two_mul {n3 n5 n6 : ℕ} (d : ℕ) (hn3 : 0 < n3) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d =
      2 * (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧
        dCode (linearCode n3 n5 n6) y = d ∧ y ⟨0, by omega⟩ = false).card := by sorry
