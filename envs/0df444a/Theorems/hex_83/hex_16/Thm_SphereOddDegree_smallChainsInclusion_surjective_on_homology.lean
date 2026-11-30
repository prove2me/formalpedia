-- Prove2me | Theorems.hex_83.hex_16.Thm_SphereOddDegree_smallChainsInclusion_surjective_on_homology
-- name    : SphereOddDegree.smallChainsInclusion_surjective_on_homology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:17.924022+00:00
-- url     : https://prove2.me/theorems/8316a971-27fd-59e1-a87c-b420c7b82744
-- title:
--   Sphere Odd Degree: small Chains Inclusion surjective on homology
-- statement:
--   **The inclusion of small chains is surjective on homology** in every degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologySurjectivity.lean#L34-L118
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologySurjectivity.lean#L34-L118

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.smallChainsInclusion_surjective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Surjective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by sorry
