-- Prove2me | Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree
-- name    : Nikodym.LowerBound.finrank_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:39.347062+00:00
-- url     : https://prove2.me/theorems/cd5055bd-73e2-5288-a748-4754e3c36e9b
-- title:
--   Lower Bound: finrank restrict Total Degree
-- statement:
--   Blueprint F01: `dim_K P_{d,≤t} = (t + d).choose d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L114-L118
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L114-L118

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.finrank_restrictTotalDegree (t : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin d) K t) = (t + d).choose d := by sorry
