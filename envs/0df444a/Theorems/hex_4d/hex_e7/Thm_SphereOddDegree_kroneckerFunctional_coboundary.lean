-- Prove2me | Theorems.hex_4d.hex_e7.Thm_SphereOddDegree_kroneckerFunctional_coboundary
-- name    : SphereOddDegree.kroneckerFunctional_coboundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:55.380858+00:00
-- url     : https://prove2.me/theorems/4de76599-c120-52ea-9945-1b64ca7989ef
-- title:
--   Sphere Odd Degree: kronecker Functional coboundary
-- statement:
--   The Sphere Odd Degree construction uses the kronecker Functional coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L161-L168
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L161-L168

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.kroneckerFunctional_coboundary (X : TopCat.{0}) (m : ℕ)
    (η : singularCochainGroup (ZMod 2) X m)
    (hcoc : cochainCoboundary (ZMod 2) X (m + 1) (cochainCoboundary (ZMod 2) X m η) = 0) :
    kroneckerFunctional X (m + 1) (cochainCoboundary (ZMod 2) X m η) hcoc = 0 := by sorry
