-- Prove2me | Theorems.hex_9f.hex_d8.Thm_Nikodym_LowerBound_exists_mvPolynomial_algHom_injective_isIntegral
-- name    : Nikodym.LowerBound.exists_mvPolynomial_algHom_injective_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:00:05.166051+00:00
-- url     : https://prove2.me/theorems/9fd812e2-7f47-540d-bb7f-75982b95f65f
-- title:
--   Lower Bound: exists mv Polynomial alg Hom injective is Integral
-- statement:
--   Blueprint A01 (2): **Noether normalization gives the dimension.** There is an injective
--   `K`-algebra map from a polynomial ring in `s` variables into `A`, over which `A` is integral, and
--   `s` is the Krull dimension of `A`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L150-L160
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L150-L160

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
variable (A)

theorem Nikodym.LowerBound.exists_mvPolynomial_algHom_injective_isIntegral :
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) K →ₐ[K] A), Function.Injective g ∧
      (g : MvPolynomial (Fin s) K →+* A).IsIntegral ∧ ringKrullDim A = s := by sorry
