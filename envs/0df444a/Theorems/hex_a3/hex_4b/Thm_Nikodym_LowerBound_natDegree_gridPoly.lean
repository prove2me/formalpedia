-- Prove2me | Theorems.hex_a3.hex_4b.Thm_Nikodym_LowerBound_natDegree_gridPoly
-- name    : Nikodym.LowerBound.natDegree_gridPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:27.926817+00:00
-- url     : https://prove2.me/theorems/a34b2ceb-2156-5551-a0c8-60bdf07138b8
-- title:
--   Lower Bound: nat Degree grid Poly
-- statement:
--   Blueprint G01: the grid polynomial has degree `q = |F|`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L265-L267
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L265-L267

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}

theorem Nikodym.LowerBound.natDegree_gridPoly : (gridPoly F K).natDegree = Fintype.card F := by sorry
