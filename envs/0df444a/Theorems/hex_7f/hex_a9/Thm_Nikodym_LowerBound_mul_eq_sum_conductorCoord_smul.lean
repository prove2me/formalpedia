-- Prove2me | Theorems.hex_7f.hex_a9.Thm_Nikodym_LowerBound_mul_eq_sum_conductorCoord_smul
-- name    : Nikodym.LowerBound.mul_eq_sum_conductorCoord_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:11:28.573927+00:00
-- url     : https://prove2.me/theorems/7fa9043f-0f74-5f25-b897-028bfa42541b
-- title:
--   Lower Bound: mul eq sum conductor Coord smul
-- statement:
--   Node A08 (step 3): `(c * c) • x * r j = ∑ i, A i j • r i` with
--   `A i j := conductorCoord (c • x * r j) i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L283-L285
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L283-L285

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {ι : Type*} [Fintype ι]
  {r : ι → R} (hli : LinearIndependent S r) {c : S}
  (hc : ∀ x : R, c • x ∈ Submodule.span S (Set.range r))

theorem Nikodym.LowerBound.mul_eq_sum_conductorCoord_smul (x : R) (j : ι) :
    (c * c) • x * r j = ∑ i, conductorCoord hli hc (c • x * r j) i • r i := by sorry
