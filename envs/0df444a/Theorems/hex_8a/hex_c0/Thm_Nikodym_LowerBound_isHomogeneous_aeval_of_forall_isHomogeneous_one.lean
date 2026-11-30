-- Prove2me | Theorems.hex_8a.hex_c0.Thm_Nikodym_LowerBound_isHomogeneous_aeval_of_forall_isHomogeneous_one
-- name    : Nikodym.LowerBound.isHomogeneous_aeval_of_forall_isHomogeneous_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:15.518123+00:00
-- url     : https://prove2.me/theorems/8ac0ed73-6963-587b-8c04-beb9885d7954
-- title:
--   Lower Bound: is Homogeneous aeval of forall is Homogeneous one
-- statement:
--   Blueprint J02 (auxiliary): substituting linear forms into a form of degree `n` gives a form
--   of degree `n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L59-L63
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L59-L63

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}

theorem Nikodym.LowerBound.isHomogeneous_aeval_of_forall_isHomogeneous_one (hy : ∀ i, (y i).IsHomogeneous 1)
    {n : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.IsHomogeneous n) :
    (aeval y G).IsHomogeneous n := by sorry
