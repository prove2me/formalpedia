-- Prove2me | Theorems.hex_7a.hex_e0.Thm_N4Code_linY3_true_implies
-- name    : N4Code.linY3_true_implies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:56.641926+00:00
-- url     : https://prove2.me/theorems/7ae0634e-7ae3-5a99-81d0-299752689b40
-- title:
--   N4 Code: lin Y3 true implies
-- statement:
--   Y3 with `y t = true`: d1 = d2 and d3, d4 ≥ d1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1432-L1534
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1432-L1534

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_true_implies {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (hy : linY3 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by sorry
