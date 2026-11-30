-- Prove2me | Theorems.hex_a9.hex_ee.Thm_N4Code_linY5_false_implies
-- name    : N4Code.linY5_false_implies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:24.366647+00:00
-- url     : https://prove2.me/theorems/a9eeaf05-bd93-4f05-b6fb-9aef8d56f57e
-- title:
--   N4 Code: lin Y5 false implies
-- statement:
--   Y5 with `y t = false`: d1 + 1 = d3 (i.e. d_O + 1 = d_P-row).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1805-L1884
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1805-L1884

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_false_implies {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by sorry
