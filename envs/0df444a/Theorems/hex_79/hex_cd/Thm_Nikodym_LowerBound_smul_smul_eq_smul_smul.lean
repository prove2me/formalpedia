-- Prove2me | Theorems.hex_79.hex_cd.Thm_Nikodym_LowerBound_smul_smul_eq_smul_smul
-- name    : Nikodym.LowerBound.smul_smul_eq_smul_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:08.222712+00:00
-- url     : https://prove2.me/theorems/79cd1a1f-ba5c-5fa2-8952-f2adb978a826
-- title:
--   Lower Bound: smul smul eq smul smul
-- statement:
--   Node A08: in the shared setting, `(a • p) • x = a • (p • x)` for `a : K`, `p : S`, `x : R`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L354-L359
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L354-L359

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.smul_smul_eq_smul_smul [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (a : K) (p : MvPolynomial (Fin s) K) (x : MvPolynomial (Fin n) K ⧸ J) :
    (a • p) • x = a • (p • x) := by sorry
