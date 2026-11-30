-- Prove2me | Theorems.hex_bf.hex_43.Thm_N4Code_linAlpha3_eq_two_mul
-- name    : N4Code.linAlpha3_eq_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:54.964238+00:00
-- url     : https://prove2.me/theorems/bf43f608-612d-5fe9-acca-7ba5f1160556
-- title:
--   N4 Code: lin Alpha3 eq two mul
-- statement:
--   α³(d) is twice the number of Y3 witnesses with `y t = true` (eq. cli8).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3793-L3867
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3793-L3867

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha3_eq_two_mul {n3 n5 n6 : ℕ} (d : ℕ) (hn3 : 0 < n3) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ d =
      2 * (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧
        dCode (linearCode n3 n5 n6) y = d ∧ y ⟨0, by omega⟩ = true).card := by sorry
