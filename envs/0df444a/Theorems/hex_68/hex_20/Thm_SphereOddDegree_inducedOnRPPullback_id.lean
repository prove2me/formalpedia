-- Prove2me | Theorems.hex_68.hex_20.Thm_SphereOddDegree_inducedOnRPPullback_id
-- name    : SphereOddDegree.inducedOnRPPullback_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:37:35.448904+00:00
-- url     : https://prove2.me/theorems/682096c4-62f9-5ec9-850e-f04ab9beceaa
-- title:
--   Sphere Odd Degree: induced On RPPullback id
-- statement:
--   Functoriality at the identity: the pullback of the descended identity map is
--   the identity on `H^k(RP n; F₂)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L94-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L94-L99

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_id (n k : ℕ) :
    inducedOnRPPullback (ContinuousMap.id (Sphere n)) (isOddMap_id n) k
      = 𝟙 (rpCohomology n k) := by sorry
