-- Prove2me | Theorems.hex_7c.hex_98.Thm_Nikodym_LowerBound_conductorCoord_mem
-- name    : Nikodym.LowerBound.conductorCoord_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:12:13.936684+00:00
-- url     : https://prove2.me/theorems/7c984be7-25d4-5cda-8509-ed8ab079736a
-- title:
--   Lower Bound: conductor Coord mem
-- statement:
--   Node A08 (step 3): **if all coordinates of `c • x` lie in an ideal `I`, so do the entries of
--   the matrix `A` of `(c * c) • x`**: `c • x * r j = ∑ l, (c • x)_l • (r l * r j)` and
--   `conductorCoord` is `S`-linear.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L291-L305
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L291-L305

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
omit [Fintype ι]

theorem Nikodym.LowerBound.conductorCoord_mem {I : Ideal S} {x : R} (hx : ∀ i, conductorCoord hli hc x i ∈ I)
    (j i : ι) : conductorCoord hli hc (c • x * r j) i ∈ I := by sorry
