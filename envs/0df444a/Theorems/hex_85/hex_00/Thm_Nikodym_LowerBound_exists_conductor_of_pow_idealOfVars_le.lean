-- Prove2me | Theorems.hex_85.hex_00.Thm_Nikodym_LowerBound_exists_conductor_of_pow_idealOfVars_le
-- name    : Nikodym.LowerBound.exists_conductor_of_pow_idealOfVars_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:14.947663+00:00
-- url     : https://prove2.me/theorems/8500617a-8443-5393-8342-3f555f31301f
-- title:
--   Lower Bound: exists conductor of pow ideal Of Vars le
-- statement:
--   Blueprint A06′: **the conductor, in the shared setting.** `Module.Finite S R` comes from
--   A02.h (`finite_of_pow_idealOfVars_le'`); see `exists_conductor` for the general statement.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L327-L342
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L327-L342

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 200000

theorem Nikodym.LowerBound.exists_conductor_of_pow_idealOfVars_le [J.IsPrime]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {N : ℕ}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hb : ∃ b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin s) K))
        (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i)) :
    ∃ c : MvPolynomial (Fin s) K, c ≠ 0 ∧ ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r) := by sorry
