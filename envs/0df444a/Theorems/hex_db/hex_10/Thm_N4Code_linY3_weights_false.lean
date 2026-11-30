-- Prove2me | Theorems.hex_db.hex_10.Thm_N4Code_linY3_weights_false
-- name    : N4Code.linY3_weights_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:36:59.934391+00:00
-- url     : https://prove2.me/theorems/db101d88-cf53-5d66-b290-1bbf8d202718
-- title:
--   N4 Code: lin Y3 weights false
-- statement:
--   Y3 for `y t = false`: `d3 = d4 = dCode` and `d1, d2 ≥ d3` (paper eq. cli5).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1378-L1427
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1378-L1427

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_weights_false {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (he2 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y)
    (he0 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
    (he1 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y) :
    linY3 (linearCode n3 n5 n6) t y := by sorry
