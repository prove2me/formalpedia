-- Prove2me | Theorems.hex_9f.hex_34.Thm_Nikodym_LowerBound_scaleQuotEquiv_algebraMap
-- name    : Nikodym.LowerBound.scaleQuotEquiv_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:52.911934+00:00
-- url     : https://prove2.me/theorems/9f3428e6-786a-4dfe-9384-98dd3651b4c4
-- title:
--   Lower Bound: scale Quot Equiv algebra Map
-- statement:
--   Node A07′: **`σ_u` is compatible with the scaling `τ_u := scaleEquiv u` of `S`:**
--   `σ_u (algebraMap S R a) = algebraMap S R (τ_u a)`, since the `y i` are linear forms.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L197-L214
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L197-L214

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}

theorem Nikodym.LowerBound.scaleQuotEquiv_algebraMap (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) (u : Kˣ)
    (a : MvPolynomial (Fin s) K) :
    scaleQuotEquiv hJh u (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) a) =
      algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (scaleEquiv u a) := by sorry
