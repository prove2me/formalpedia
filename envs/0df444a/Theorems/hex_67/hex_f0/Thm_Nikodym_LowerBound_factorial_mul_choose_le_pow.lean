-- Prove2me | Theorems.hex_67.hex_f0.Thm_Nikodym_LowerBound_factorial_mul_choose_le_pow
-- name    : Nikodym.LowerBound.factorial_mul_choose_le_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:40.151361+00:00
-- url     : https://prove2.me/theorems/67f0e26d-d562-49ec-8daa-2e1beca23aaf
-- title:
--   Lower Bound: factorial mul choose le pow
-- statement:
--   Blueprint C01: `k! * (U + k).choose k ≤ (U + k) ^ k`, since `k! * (U + k).choose k` is the
--   ascending factorial `(U + 1) (U + 2) ⋯ (U + k)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L55-L58
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L55-L58

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.factorial_mul_choose_le_pow (U k : ℕ) :
    k.factorial * (U + k).choose k ≤ (U + k) ^ k := by sorry
