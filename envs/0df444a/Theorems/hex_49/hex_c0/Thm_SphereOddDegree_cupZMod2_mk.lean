-- Prove2me | Theorems.hex_49.hex_c0.Thm_SphereOddDegree_cupZMod2_mk
-- name    : SphereOddDegree.cupZMod2_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:31:21.171701+00:00
-- url     : https://prove2.me/theorems/49c0826f-e864-52e9-982c-701437833cbf
-- title:
--   Sphere Odd Degree: cup ZMod2 mk
-- statement:
--   **Well-definedness / computation rule.** The cup of the classes of two
--   cocycles is the class of their cochain cup.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L490-L501
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L490-L501

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_ac.hex_65.Thm_SphereOddDegree_cochainCupZMod2_respects_cocycles

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cupZMod2_mk {X : TopCat.{0}} {p q : ℕ}
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cupZMod2 (cocycleClass X p φ hφ) (cocycleClass X q ψ hψ)
      = cocycleClass X (p + q) (cochainCup p q φ ψ)
          (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ) := by sorry
