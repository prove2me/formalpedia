-- Prove2me | Theorems.hex_51.hex_72.Thm_N4Code_linY3_witness_even
-- name    : N4Code.linY3_witness_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:23.911428+00:00
-- url     : https://prove2.me/theorems/5172298b-a5d8-4857-8f16-5c9240f19761
-- title:
--   N4 Code: lin Y3 witness even
-- statement:
--   All-even case-2 witness: `w3 = n3/2, w5 = n5/2, w6 = n6/2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3311-L3355
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3311-L3355

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_witness_even {n3 n5 n6 : ℕ} (hn3e : Even n3) (hn5e : Even n5)
    (hn6e : Even n6) (hn3 : 2 ≤ n3) :
    ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by sorry
