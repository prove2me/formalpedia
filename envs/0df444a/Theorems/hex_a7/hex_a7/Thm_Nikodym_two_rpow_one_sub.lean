-- Prove2me | Theorems.hex_a7.hex_a7.Thm_Nikodym_two_rpow_one_sub
-- name    : Nikodym.two_rpow_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:24.638307+00:00
-- url     : https://prove2.me/theorems/a7a764b7-89db-57aa-be83-7097ccae7871
-- title:
--   Nikodym: two rpow one sub
-- statement:
--   Blueprint M02: `2 ^ (1 - (k + 1)) = 2⁻¹ ^ k` as real numbers.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L38-L40
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L38-L40

import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.two_rpow_one_sub (k : ℕ) : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)) = (2 : ℝ)⁻¹ ^ k := by sorry
