-- Prove2me | Theorems.hex_c3.hex_6f.Thm_Nikodym_LowerBound_noZeroSMulDivisors_of_halg
-- name    : Nikodym.LowerBound.noZeroSMulDivisors_of_halg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:50.513797+00:00
-- url     : https://prove2.me/theorems/c36f9c99-c2c9-4eee-b785-df5e14219df9
-- title:
--   Lower Bound: no Zero SMul Divisors of halg
-- statement:
--   Blueprint A06′: in the shared setting (`J` prime), `R` has no `S`-torsion.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L252-L262
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L252-L262

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.noZeroSMulDivisors_of_halg [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J)) :
    NoZeroSMulDivisors (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by sorry
