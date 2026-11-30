-- Prove2me | Theorems.hex_b1.hex_52.Thm_Nikodym_Scaffold_D_dvd_D
-- name    : Nikodym.Scaffold.D_dvd_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:23:25.223707+00:00
-- url     : https://prove2.me/theorems/b152396b-0a5f-59a9-b16b-006765d8826b
-- title:
--   Scaffold: D dvd D
-- statement:
--   Blueprint D01: `D Q i ∣ D Q j` for `i ≤ j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L153-L157
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L153-L157

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_dvd_D (Q : Fin k → ℕ) {i j : Fin k} (hij : i ≤ j) : D Q i ∣ D Q j := by sorry
