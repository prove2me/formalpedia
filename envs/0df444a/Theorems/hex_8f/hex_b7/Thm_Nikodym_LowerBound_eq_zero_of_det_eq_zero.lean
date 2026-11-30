-- Prove2me | Theorems.hex_8f.hex_b7.Thm_Nikodym_LowerBound_eq_zero_of_det_eq_zero
-- name    : Nikodym.LowerBound.eq_zero_of_det_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:00:11.676482+00:00
-- url     : https://prove2.me/theorems/8fb728d1-ead5-578e-8bdb-c0e3fee4e7dd
-- title:
--   Lower Bound: eq zero of det eq zero
-- statement:
--   Node A08 (step 6): **a linear relation with a singular matrix forces `u = 0`.** If
--   `u * r j = ∑ i, A i j • r i` for an `S`-linearly independent family `r` in a domain `R` and
--   `A.det = 0`, then `u = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L75-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L75-L96

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.eq_zero_of_det_eq_zero {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [Algebra S R] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → R}
    (hli : LinearIndependent S r) {u : R} {A : Matrix ι ι S}
    (hA : ∀ j, u * r j = ∑ i, A i j • r i) (hdet : A.det = 0) : u = 0 := by sorry
