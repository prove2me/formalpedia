-- Prove2me | Theorems.hex_9c.hex_49.Thm_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous
-- name    : Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:28.091004+00:00
-- url     : https://prove2.me/theorems/9c49ac99-149e-56a4-a705-d5f161113408
-- title:
--   Lower Bound: homogeneous Component mul of is Homogeneous
-- statement:
--   Blueprint A02/B01 (risk 3): the degree-`(m + n)` component of `F * G`, for a form `F` of
--   degree `m`, is `F` times the degree-`n` component of `G`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L154-L165
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L154-L165

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous {F : MvPolynomial σ K} {m : ℕ}
    (hF : F.IsHomogeneous m) (n : ℕ) (G : MvPolynomial σ K) :
    homogeneousComponent (m + n) (F * G) = F * homogeneousComponent n G := by sorry
