-- Prove2me | Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
-- name    : P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:12:59.572622+00:00
-- url     : https://prove2.me/theorems/aa09b64c-f697-4b8a-af52-41bb38d6d974
-- title:
--   P2 M Sphere Odd Degree singular Homology  map id d5c60d7198fc: P2 M Sphere Odd Degree singular Homology  map id d5c60d7198fc
-- statement:
--   Functoriality: the integral singular homology functor preserves identities.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L46-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L46-L48

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc (X : TopCat.{0}) (n : ℕ) :
    (singularHomologyℤ n).map (𝟙 X) = 𝟙 _ := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_id» := P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
