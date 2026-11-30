-- Prove2me | Theorems.hex_77.hex_ee.Thm_Nikodym_LowerBound_gridIdeal_pow_le_pointIdeal_pow
-- name    : Nikodym.LowerBound.gridIdeal_pow_le_pointIdeal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:32.773536+00:00
-- url     : https://prove2.me/theorems/77eeaf1b-a7b7-5ae9-a34a-0259a2480fd3
-- title:
--   Lower Bound: grid Ideal pow le point Ideal pow
-- statement:
--   Blueprint G02: `J ^ r ≤ 𝔪_{ι x} ^ r` for every grid point `x`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L170-L172
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L170-L172

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.gridIdeal_pow_le_pointIdeal_pow (x : Fin d → F) (r : ℕ) :
    gridIdeal (fun _ ↦ gridPoly F K) ^ r ≤ pointIdeal (fun i ↦ algebraMap F K (x i)) ^ r := by sorry
