-- Prove2me | Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee
-- name    : P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:34:48.859227+00:00
-- url     : https://prove2.me/theorems/7c7b8515-a8a8-5f1c-8f62-68ae0a2105af
-- title:
--   P2 M Nikodym Lower Bound finite of pow ideal Of Vars le  3b0dc52104ee: P2 M Nikodym Lower Bound finite of pow ideal Of Vars le  3b0dc52104ee
-- statement:
--   Blueprint A02.h: **module-finiteness of `Q ⧸ J` over `MvPolynomial (Fin s) K`** (acting through
--   `X i ↦ mk J (y i)`) from `𝔪ₙ ^ N ≤ J ⊔ (y)`; version with the algebra structure as a hypothesis.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L439-L448
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L439-L448

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000

theorem P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by sorry

alias «Nikodym».«LowerBound».«finite_of_pow_idealOfVars_le'» := P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee
