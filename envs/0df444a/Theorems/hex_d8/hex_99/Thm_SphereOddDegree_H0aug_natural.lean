-- Prove2me | Theorems.hex_d8.hex_99.Thm_SphereOddDegree_H0aug_natural
-- name    : SphereOddDegree.H0aug_natural
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:22.654115+00:00
-- url     : https://prove2.me/theorems/d8998186-6f5a-4291-9069-1a73bb9263b4
-- title:
--   Sphere Odd Degree: H0aug natural
-- statement:
--   The Sphere Odd Degree construction uses the H0aug natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L46-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L46-L55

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

theorem SphereOddDegree.H0aug_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    (singularHomologyℤ 0).map f ≫ H0aug Z = H0aug Y := by sorry
