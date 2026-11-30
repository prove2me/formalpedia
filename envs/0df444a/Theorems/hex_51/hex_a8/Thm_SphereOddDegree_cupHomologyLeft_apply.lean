-- Prove2me | Theorems.hex_51.hex_a8.Thm_SphereOddDegree_cupHomologyLeft_apply
-- name    : SphereOddDegree.cupHomologyLeft_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:39:52.681135+00:00
-- url     : https://prove2.me/theorems/51a8a682-7078-421f-b608-6f8dd5814822
-- title:
--   Sphere Odd Degree: cup Homology Left apply
-- statement:
--   `cupHomologyLeft` on the class of `φ` is the class of `φ ⌣ ψ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L429-L439
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L429-L439

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_ac.hex_65.Thm_SphereOddDegree_cochainCupZMod2_respects_cocycles

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cupHomologyLeft_apply (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cupHomologyLeft X p q ψ hψ).hom (cocycleClass X p φ hφ)
      = cocycleClass X (p + q) (cochainCup p q φ ψ)
          (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ) := by sorry
