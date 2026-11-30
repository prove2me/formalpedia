-- Prove2me | Theorems.hex_5d.hex_9e.Thm_N4Code_lin_dRow0_flip_true
-- name    : N4Code.lin_dRow0_flip_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:45.981626+00:00
-- url     : https://prove2.me/theorems/5d9ef74a-99f5-41a3-8503-c9f0a7eebe59
-- title:
--   N4 Code: lin d Row0 flip true
-- statement:
--   Flipping a type-3 column with `y t = true` decreases row-1 distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1150-L1159
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1150-L1159

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow0_flip_true {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flipBit t y) + 1 =
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by sorry
