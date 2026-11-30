-- Prove2me | Theorems.hex_c1.hex_8a.Thm_P2M_SphereOddDegree_homology__cupHomologyRight_16cdd5418485
-- name    : P2M_SphereOddDegree_homology__cupHomologyRight_16cdd5418485
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:35:00.978648+00:00
-- url     : https://prove2.me/theorems/c18aec95-5795-5818-a164-0058c2def963
-- title:
--   P2 M Sphere Odd Degree homology  cup Homology Right 16cdd5418485: P2 M Sphere Odd Degree homology  cup Homology Right 16cdd5418485
-- statement:
--   The P2 M Sphere Odd Degree homology  cup Homology Right 16cdd5418485 construction uses the P2 M Sphere Odd Degree homology  cup Homology Right 16cdd5418485 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L421-L426
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L421-L426

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem P2M_SphereOddDegree_homology__cupHomologyRight_16cdd5418485 (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cochainCxZMod2 X).homologyπ q ≫ cupHomologyRight X p q φ hφ = cupRightMor' X p q φ hφ := by sorry

alias «SphereOddDegree».«homologyπ_cupHomologyRight» := P2M_SphereOddDegree_homology__cupHomologyRight_16cdd5418485
