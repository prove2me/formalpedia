-- Prove2me | Theorems.hex_d7.hex_3d.Thm_Nikodym_LowerBound_le_idealOfVars_of_isHomogeneous_of_ne_top
-- name    : Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous_of_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:31:53.629139+00:00
-- url     : https://prove2.me/theorems/d73d4b64-effb-4452-9b84-a1d21e44d50b
-- title:
--   Lower Bound: le ideal Of Vars of is Homogeneous of ne top
-- statement:
--   Blueprint A02.b: **a proper homogeneous ideal is contained in `𝔪ₙ`**: the degree-`0` component
--   of any element is a constant lying in the ideal, hence zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L155-L167
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L155-L167

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous_of_ne_top {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) : J ≤ idealOfVars (Fin n) K := by sorry
