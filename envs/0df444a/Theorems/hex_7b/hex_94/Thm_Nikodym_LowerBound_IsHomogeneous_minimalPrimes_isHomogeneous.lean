-- Prove2me | Theorems.hex_7b.hex_94.Thm_Nikodym_LowerBound_IsHomogeneous_minimalPrimes_isHomogeneous
-- name    : Nikodym.LowerBound.IsHomogeneous.minimalPrimes_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:11:06.47615+00:00
-- url     : https://prove2.me/theorems/7b9440c8-61ce-593c-854a-f48942aeb36c
-- title:
--   Is Homogeneous: minimal Primes is Homogeneous
-- statement:
--   Blueprint A02.c: **the minimal primes of a homogeneous ideal are homogeneous.** For
--   `q ∈ J.minimalPrimes`, the homogeneous core of `q` is a prime containing `J` and contained in `q`,
--   hence equal to `q` by minimality.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L71-L80
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L71-L80

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι σ A : Type*} [CommRing A] [AddCommMonoid ι] [LinearOrder ι]
  [IsOrderedCancelAddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

theorem Nikodym.LowerBound.IsHomogeneous.minimalPrimes_isHomogeneous {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    {q : Ideal A} (hq : q ∈ J.minimalPrimes) : q.IsHomogeneous 𝒜 := by sorry
