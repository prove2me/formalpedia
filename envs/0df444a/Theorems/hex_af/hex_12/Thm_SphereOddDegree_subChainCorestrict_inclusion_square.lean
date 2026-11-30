-- Prove2me | Theorems.hex_af.hex_12.Thm_SphereOddDegree_subChainCorestrict_inclusion_square
-- name    : SphereOddDegree.subChainCorestrict_inclusion_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:49.281791+00:00
-- url     : https://prove2.me/theorems/af12a7eb-f6e0-5726-bbbb-dff77780c2b4
-- title:
--   Sphere Odd Degree: sub Chain Corestrict inclusion square
-- statement:
--   The Sphere Odd Degree construction uses the sub Chain Corestrict inclusion square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L148-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L148-L163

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

theorem SphereOddDegree.subChainCorestrict_inclusion_square (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    subChainCorestrict ℤ X S ≫ subChainInclusion S T h
      = singularChainℤ.map (setInclusionTopCat X S T h) ≫ subChainCorestrict ℤ X T := by sorry
