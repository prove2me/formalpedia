-- Prove2me | Theorems.hex_b3.hex_ec.Thm_SphereOddDegree_cohPullback_cocycleClass
-- name    : SphereOddDegree.cohPullback_cocycleClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:32:02.904248+00:00
-- url     : https://prove2.me/theorems/b3ecd13d-57f0-48a9-89d2-9b1bc7b00991
-- title:
--   Sphere Odd Degree: coh Pullback cocycle Class
-- statement:
--   The Sphere Odd Degree construction uses the coh Pullback cocycle Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L532-L557
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L532-L557

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cohPullback_cocycleClass {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) (hφ : cochainCoboundary (ZMod 2) Y n φ = 0) :
    (cohPullback f n).hom (cocycleClass Y n φ hφ)
      = cocycleClass X n (cochainPullback f n φ) (cochainPullback_cocycle f n φ hφ) := by sorry
