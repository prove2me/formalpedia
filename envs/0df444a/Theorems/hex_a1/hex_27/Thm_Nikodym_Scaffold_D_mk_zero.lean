-- Prove2me | Theorems.hex_a1.hex_27.Thm_Nikodym_Scaffold_D_mk_zero
-- name    : Nikodym.Scaffold.D_mk_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:49.294792+00:00
-- url     : https://prove2.me/theorems/a127c5ca-93bf-4fb6-bf4c-534d3fb7d2a4
-- title:
--   Scaffold: D mk zero
-- statement:
--   Blueprint D01: `D Q i = 1` for `i = ⟨0, _⟩`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L115-L118
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L115-L118

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_mk_zero (Q : Fin k → ℕ) (hk : 0 < k) : D Q ⟨0, hk⟩ = 1 := by sorry
