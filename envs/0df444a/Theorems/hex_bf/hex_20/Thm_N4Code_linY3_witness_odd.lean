-- Prove2me | Theorems.hex_bf.hex_20.Thm_N4Code_linY3_witness_odd
-- name    : N4Code.linY3_witness_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:18.337212+00:00
-- url     : https://prove2.me/theorems/bf20b232-b27d-4adc-b4cd-f8ab9631c662
-- title:
--   N4 Code: lin Y3 witness odd
-- statement:
--   All-odd case-2 witness: `w3 = (n3−1)/2, w5 = (n5−1)/2, w6 = (n6+1)/2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3264-L3308
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3264-L3308

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_witness_odd {n3 n5 n6 : ℕ} (hn3odd : Odd n3) (hn5odd : Odd n5)
    (hn6odd : Odd n6) (hn3 : 3 ≤ n3) :
    ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by sorry
