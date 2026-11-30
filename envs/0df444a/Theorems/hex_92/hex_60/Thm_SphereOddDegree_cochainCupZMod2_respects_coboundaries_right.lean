-- Prove2me | Theorems.hex_92.hex_60.Thm_SphereOddDegree_cochainCupZMod2_respects_coboundaries_right
-- name    : SphereOddDegree.cochainCupZMod2_respects_coboundaries_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:51:53.902747+00:00
-- url     : https://prove2.me/theorems/92601069-ce89-5f82-bd2e-a38d464ec327
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 respects coboundaries right
-- statement:
--   **The cup product respects coboundaries in the right factor.** If `φ` is a
--   cocycle, then changing the right factor by a coboundary `δη` changes the cup
--   product by the coboundary `cast (δ(φ ⌣ η))`:
--
--   ```text
--   φ ⌣ (ψ + δη) = φ ⌣ ψ + cast (δ(φ ⌣ η)).
--   ```
--
--   Thus cohomologous right factors yield cohomologous cups: the cup product descends
--   to cohomology classes in the right variable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L184-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L184-L193

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_respects_coboundaries_right {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p)
    (ψ : singularCochainGroup (ZMod 2) X (q + 1))
    (η : singularCochainGroup (ZMod 2) X q)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    cochainCup p (q + 1) φ (ψ + cochainCoboundary (ZMod 2) X q η)
      = cochainCup p (q + 1) φ ψ
        + cochainCast (aw_degree_right_succ p q).symm
            (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ η)) := by sorry
