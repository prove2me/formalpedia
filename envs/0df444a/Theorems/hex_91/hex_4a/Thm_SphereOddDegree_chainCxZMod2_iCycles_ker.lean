-- Prove2me | Theorems.hex_91.hex_4a.Thm_SphereOddDegree_chainCxZMod2_iCycles_ker
-- name    : SphereOddDegree.chainCxZMod2_iCycles_ker
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:37:29.783352+00:00
-- url     : https://prove2.me/theorems/914a68d1-8d11-583b-9ecb-5f46cc360c10
-- title:
--   Sphere Odd Degree: chain Cx ZMod2 i Cycles ker
-- statement:
--   The Sphere Odd Degree construction uses the chain Cx ZMod2 i Cycles ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L296-L299
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L296-L299

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.chainCxZMod2_iCycles_ker (X : TopCat.{0}) (n : ℕ) :
    LinearMap.ker ((chainCxZMod2 X).iCycles n).hom = ⊥ := by sorry
