-- Prove2me | Theorems.hex_b0.hex_42.Thm_N4Code_linAlpha3_zero_of_ge_n5m
-- name    : N4Code.linAlpha3_zero_of_ge_n5m
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:00.688347+00:00
-- url     : https://prove2.me/theorems/b042a565-40f7-5f21-97dc-e2bfb6ad0548
-- title:
--   N4 Code: lin Alpha3 zero of ge n5m
-- statement:
--   α³(d+1) = 0 for `d ≥ n5 + m`: the `y t = true` half has
--   `2·w5 ≥ 2(d+1) − n3 − n6 > 2·n5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4492-L4512
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4492-L4512

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha3_zero_of_ge_n5m {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hd : n5 + m ≤ d) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) = 0 := by sorry
