-- Prove2me | Theorems.hex_d9.hex_f7.Thm_N4Code_linY5_true_implies
-- name    : N4Code.linY5_true_implies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:19.23008+00:00
-- url     : https://prove2.me/theorems/d9f7e005-230f-4f1b-a95a-42c93b00dbfb
-- title:
--   N4 Code: lin Y5 true implies
-- statement:
--   Y5 with `y t = true`: d2 = d4 + 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1726-L1802
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1726-L1802

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_true_implies {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y + 1 := by sorry
