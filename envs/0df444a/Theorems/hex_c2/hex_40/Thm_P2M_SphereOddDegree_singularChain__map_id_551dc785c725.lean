-- Prove2me | Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
-- name    : P2M_SphereOddDegree_singularChain__map_id_551dc785c725
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:13:43.675156+00:00
-- url     : https://prove2.me/theorems/c240c8d7-fcdb-4dc3-81c6-f04d9ebcca9f
-- title:
--   P2 M Sphere Odd Degree singular Chain  map id 551dc785c725: P2 M Sphere Odd Degree singular Chain  map id 551dc785c725
-- statement:
--   Functoriality: the integral singular chain complex functor preserves
--   identities.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L67-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L67-L69

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularChain__map_id_551dc785c725 (X : TopCat.{0}) :
    singularChainℤ.map (𝟙 X) = 𝟙 _ := by sorry

alias «SphereOddDegree».«singularChainℤ_map_id» := P2M_SphereOddDegree_singularChain__map_id_551dc785c725
