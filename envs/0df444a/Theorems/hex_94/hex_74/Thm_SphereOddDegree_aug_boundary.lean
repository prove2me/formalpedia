-- Prove2me | Theorems.hex_94.hex_74.Thm_SphereOddDegree_aug_boundary
-- name    : SphereOddDegree.aug_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:10.65579+00:00
-- url     : https://prove2.me/theorems/947487b5-9c3e-55bb-83a8-c633b3f5ff2e
-- title:
--   Sphere Odd Degree: aug boundary
-- statement:
--   The Sphere Odd Degree construction uses the aug boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L96-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L96-L119

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}

theorem SphereOddDegree.aug_boundary (c : singularChainGroup ℤ X 1) :
    (aug X).hom ((singularBoundary ℤ X 0).hom c) = 0 := by sorry
