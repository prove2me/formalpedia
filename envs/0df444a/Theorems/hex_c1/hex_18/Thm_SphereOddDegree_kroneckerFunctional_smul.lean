-- Prove2me | Theorems.hex_c1.hex_18.Thm_SphereOddDegree_kroneckerFunctional_smul
-- name    : SphereOddDegree.kroneckerFunctional_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:31.659519+00:00
-- url     : https://prove2.me/theorems/c1185237-e6f9-5c0c-b092-44c98c278f8c
-- title:
--   Sphere Odd Degree: kronecker Functional smul
-- statement:
--   The Sphere Odd Degree construction uses the kronecker Functional smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L138-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L138-L153

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.kroneckerFunctional_smul (X : TopCat.{0}) (n : ℕ) (s : ZMod 2)
    (φ : singularCochainGroup (ZMod 2) X n)
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0)
    (hsφ : cochainCoboundary (ZMod 2) X n (s • φ) = 0) :
    kroneckerFunctional X n (s • φ) hsφ = s • kroneckerFunctional X n φ hφ := by sorry
