-- Prove2me | Theorems.hex_c8.hex_ae.Thm_Nikodym_LowerBound_gridPoly_eval
-- name    : Nikodym.LowerBound.gridPoly_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:07.982513+00:00
-- url     : https://prove2.me/theorems/c8aee438-d759-5739-80c8-c4ac8117eed1
-- title:
--   Lower Bound: grid Poly eval
-- statement:
--   Blueprint G01: the grid polynomial vanishes on `ι (F)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L272-L274
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L272-L274

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
variable {F}

theorem Nikodym.LowerBound.gridPoly_eval (a : F) : (gridPoly F K).eval (algebraMap F K a) = 0 := by sorry
