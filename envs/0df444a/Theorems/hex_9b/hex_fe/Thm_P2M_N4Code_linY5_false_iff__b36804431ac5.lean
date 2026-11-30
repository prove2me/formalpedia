-- Prove2me | Theorems.hex_9b.hex_fe.Thm_P2M_N4Code_linY5_false_iff__b36804431ac5
-- name    : P2M_N4Code_linY5_false_iff__b36804431ac5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:52.515869+00:00
-- url     : https://prove2.me/theorems/9bfe0757-8071-4875-a455-c3d1c52adc79
-- title:
--   P2 M N4 Code lin Y5 false iff  b36804431ac5: P2 M N4 Code lin Y5 false iff  b36804431ac5
-- statement:
--   Y5 at the first column with `y t = false`: the weight form (eq. cli6),
--   with `hm : n3 + n6 = 2m + 1` and `d ≥ m`.  The bounds are written without
--   subtractions (`2w3 + (n5+n6) ≥ 2d+2` and `2w3 + 2d ≤ n3+n5+2m−2`) so that
--   `omega` can use them directly.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2190-L2245
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2190-L2245

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem P2M_N4Code_linY5_false_iff__b36804431ac5 {n3 n5 n6 d m : ℕ} (y : Word (n3 + n5 + n6))
    (hn3 : 0 < n3) (hpar : Even (n5 + n6)) (hm : n3 + n6 = 2 * m + 1)
    (ht : y ⟨0, by omega⟩ = false) (hd : dCode (linearCode n3 n5 n6) y = d)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) :
    linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ↔
      w_i (linearCode n3 n5 n6) 5 y = d - m ∧
      w_i (linearCode n3 n5 n6) 6 y = m - w_i (linearCode n3 n5 n6) 3 y ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2 := by sorry

alias «N4Code».«linY5_false_iff'» := P2M_N4Code_linY5_false_iff__b36804431ac5
