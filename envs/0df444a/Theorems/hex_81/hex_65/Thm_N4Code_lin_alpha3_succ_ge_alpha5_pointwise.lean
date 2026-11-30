-- Prove2me | Theorems.hex_81.hex_65.Thm_N4Code_lin_alpha3_succ_ge_alpha5_pointwise
-- name    : N4Code.lin_alpha3_succ_ge_alpha5_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:55.35217+00:00
-- url     : https://prove2.me/theorems/8165077e-f31f-4967-b3a5-8adeacc1afd5
-- title:
--   N4 Code: lin alpha3 succ ge alpha5 pointwise
-- statement:
--   Pointwise comparison α³(d+1) ≥ α⁵(d) for all `d`, in the strict
--   sub-case `n3 > n5+1` of `thm:linearcompare` (Theorem 12) case 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5701-L5717
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5701-L5717

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.lin_alpha3_succ_ge_alpha5_pointwise {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3) (hgt : n5 + 1 < n3)
    (hpar35 : Even (n3 - 1) ↔ Even n5) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) ≥
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by sorry
