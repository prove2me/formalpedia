-- Prove2me | Theorems.hex_55.hex_2f.Thm_N4Code_lin_dRow0_flip_false
-- name    : N4Code.lin_dRow0_flip_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:14.407085+00:00
-- url     : https://prove2.me/theorems/552f4065-0480-435f-b411-3840c7cd700a
-- title:
--   N4 Code: lin d Row0 flip false
-- statement:
--   Flipping a type-3 column with `y t = false` increases row-1 distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1210-L1225
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1210-L1225

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow0_flip_false {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 := by sorry
