-- Prove2me | Theorems.hex_5d.hex_51.Thm_Nikodym_LowerBound_coe_eq_sum_repr_span_smul
-- name    : Nikodym.LowerBound.coe_eq_sum_repr_span_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:01:44.300598+00:00
-- url     : https://prove2.me/theorems/5d5135c3-c16a-5aeb-a0bd-9d1afd235a23
-- title:
--   Lower Bound: coe eq sum repr span smul
-- statement:
--   Node A08 (step 2): the coordinates of an element of `span S (range r)` in the basis
--   `Module.Basis.span hli`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L100-L106
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L100-L106

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.coe_eq_sum_repr_span_smul {S R : Type*} [Ring S] [AddCommGroup R] [Module S R]
    {ι : Type*} [Fintype ι] {r : ι → R} (hli : LinearIndependent S r)
    (m : Submodule.span S (Set.range r)) :
    (m : R) = ∑ i, (Module.Basis.span hli).repr m i • r i := by sorry
