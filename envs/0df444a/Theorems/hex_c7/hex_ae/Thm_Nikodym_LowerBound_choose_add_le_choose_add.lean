-- Prove2me | Theorems.hex_c7.hex_ae.Thm_Nikodym_LowerBound_choose_add_le_choose_add
-- name    : Nikodym.LowerBound.choose_add_le_choose_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:19.898075+00:00
-- url     : https://prove2.me/theorems/c7aeb951-f6cf-5b56-a53a-f54813cdfa77
-- title:
--   Lower Bound: choose add le choose add
-- statement:
--   Blueprint J02 (auxiliary): `(t + a).choose a ≤ (t + b).choose b` for `a ≤ b`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L165-L168
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L165-L168

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.choose_add_le_choose_add {a b : ℕ} (t : ℕ) (h : a ≤ b) :
    (t + a).choose a ≤ (t + b).choose b := by sorry
