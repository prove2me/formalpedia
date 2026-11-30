-- Prove2me | Theorems.hex_6d.hex_06.Thm_Nikodym_LowerBound_pow_le_factorial_mul_choose
-- name    : Nikodym.LowerBound.pow_le_factorial_mul_choose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:07.718542+00:00
-- url     : https://prove2.me/theorems/6d0664e4-c501-49a5-bd2c-5e2904698367
-- title:
--   Lower Bound: pow le factorial mul choose
-- statement:
--   Blueprint C01: `r ^ k ≤ k! * (r + k - 1).choose k`, since `k! * (r + k - 1).choose k` is the
--   ascending factorial `r (r + 1) ⋯ (r + k - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L48-L51
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L48-L51

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.pow_le_factorial_mul_choose (r k : ℕ) :
    r ^ k ≤ k.factorial * (r + k - 1).choose k := by sorry
