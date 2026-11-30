-- Prove2me | Theorems.hex_80.hex_4c.Thm_Nikodym_LowerBound_mk_homogeneousComponent_mem_span
-- name    : Nikodym.LowerBound.mk_homogeneousComponent_mem_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:10.289919+00:00
-- url     : https://prove2.me/theorems/804cb2cc-4c46-5042-a1fe-35937a3d188b
-- title:
--   Lower Bound: mk homogeneous Component mem span
-- statement:
--   Blueprint A06′ (optional): **the span of homogeneous elements is graded.** If the `r i` are
--   homogeneous and `mk J G ∈ span S (range r)`, then so is the class of every homogeneous component
--   of `G`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L359-L398
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L359-L398

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.mk_homogeneousComponent_mem_span
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J} {e : Fin Δ → ℕ}
    (hr : ∀ i, IsHomogeneousElem J (r i) (e i)) {G : MvPolynomial (Fin n) K}
    (hG : Ideal.Quotient.mk J G ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r)) (t : ℕ) :
    Ideal.Quotient.mk J (homogeneousComponent t G) ∈
      Submodule.span (MvPolynomial (Fin s) K) (Set.range r) := by sorry
