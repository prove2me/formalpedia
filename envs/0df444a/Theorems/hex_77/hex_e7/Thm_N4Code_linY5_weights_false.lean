-- Prove2me | Theorems.hex_77.hex_e7.Thm_N4Code_linY5_weights_false
-- name    : N4Code.linY5_weights_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:23.111569+00:00
-- url     : https://prove2.me/theorems/77e7939a-cb82-55c9-a7d6-4a4407a45586
-- title:
--   N4 Code: lin Y5 weights false
-- statement:
--   Y5 for `y t = false`: `d1 + 1 = d3` and `d1 + 1 ≤ d2`, `d1 + 2 ≤ d4`
--   (row labels 0..3) force `linY5` (the reverse of `linY5_false_relations`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1999-L2066
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1999-L2066

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_weights_false {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (he0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y)
    (he1 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
    (he3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 2 ≤
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) :
    linY5 (linearCode n3 n5 n6) t y := by sorry
