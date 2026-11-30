-- Prove2me | Theorems.hex_be.hex_8a.Thm_Nikodym_LowerBound_norm_mem_range_algebraMap
-- name    : Nikodym.LowerBound.norm_mem_range_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:31.031274+00:00
-- url     : https://prove2.me/theorems/be8aead7-2428-4730-9d69-d8f3a050a0a6
-- title:
--   Lower Bound: norm mem range algebra Map
-- statement:
--   Node A07′: **the norm of an element of `R` lies in `S`.** `F` is integral over `S` (`R` is a
--   finite `S`-module by A02.h), hence so is its norm, and `S = MvPolynomial (Fin s) K` is integrally
--   closed.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L262-L285
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L262-L285

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.norm_mem_range_algebraMap
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    (F : MvPolynomial (Fin n) K ⧸ J) :
    ∃ c : MvPolynomial (Fin s) K,
      algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K)) c =
        Algebra.norm (FractionRing (MvPolynomial (Fin s) K))
          (algebraMap (MvPolynomial (Fin n) K ⧸ J)
            (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F) := by sorry
