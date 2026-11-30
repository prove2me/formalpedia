-- Prove2me | Theorems.hex_78.hex_ba.Thm_SphereOddDegree_surjective_H0aug
-- name    : SphereOddDegree.surjective_H0aug
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:49.469356+00:00
-- url     : https://prove2.me/theorems/78ba4277-b646-5275-96dd-9ccdd05d958f
-- title:
--   Sphere Odd Degree: surjective H0aug
-- statement:
--   The Sphere Odd Degree construction uses the surjective H0aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L114-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L114-L127

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.surjective_H0aug (Y : TopCat.{0}) [Nonempty ↑Y] :
    Function.Surjective (H0aug Y).hom := by sorry
