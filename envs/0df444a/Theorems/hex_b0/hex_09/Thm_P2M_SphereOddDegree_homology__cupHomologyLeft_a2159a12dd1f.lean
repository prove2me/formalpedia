-- Prove2me | Theorems.hex_b0.hex_09.Thm_P2M_SphereOddDegree_homology__cupHomologyLeft_a2159a12dd1f
-- name    : P2M_SphereOddDegree_homology__cupHomologyLeft_a2159a12dd1f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:33:16.418133+00:00
-- url     : https://prove2.me/theorems/b0096f99-1b83-516c-b65e-bcade1eb1b48
-- title:
--   P2 M Sphere Odd Degree homology  cup Homology Left a2159a12dd1f: P2 M Sphere Odd Degree homology  cup Homology Left a2159a12dd1f
-- statement:
--   The P2 M Sphere Odd Degree homology  cup Homology Left a2159a12dd1f construction uses the P2 M Sphere Odd Degree homology  cup Homology Left a2159a12dd1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L414-L419
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L414-L419

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem P2M_SphereOddDegree_homology__cupHomologyLeft_a2159a12dd1f (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cochainCxZMod2 X).homologyπ p ≫ cupHomologyLeft X p q ψ hψ = cupLeftMor X p q ψ hψ := by sorry

alias «SphereOddDegree».«homologyπ_cupHomologyLeft» := P2M_SphereOddDegree_homology__cupHomologyLeft_a2159a12dd1f
