-- Prove2me | Theorems.hex_c1.hex_58.Thm_SphereOddDegree_aug_natural
-- name    : SphereOddDegree.aug_natural
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:55.171415+00:00
-- url     : https://prove2.me/theorems/c158d99a-5cce-42f9-9b99-ea6a3f3ba1bb
-- title:
--   Sphere Odd Degree: aug natural
-- statement:
--   The Sphere Odd Degree construction uses the aug natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L25-L32
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L25-L32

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

theorem SphereOddDegree.aug_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    singularChainMap ℤ f 0 ≫ aug Z = aug Y := by sorry
