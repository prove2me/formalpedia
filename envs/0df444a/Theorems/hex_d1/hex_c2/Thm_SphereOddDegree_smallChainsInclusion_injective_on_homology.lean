-- Prove2me | Theorems.hex_d1.hex_c2.Thm_SphereOddDegree_smallChainsInclusion_injective_on_homology
-- name    : SphereOddDegree.smallChainsInclusion_injective_on_homology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:35.331986+00:00
-- url     : https://prove2.me/theorems/d1c2c6bc-2a57-536c-84d8-78d8cb4139c0
-- title:
--   Sphere Odd Degree: small Chains Inclusion injective on homology
-- statement:
--   The Sphere Odd Degree construction uses the small Chains Inclusion injective on homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L108-L151
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L108-L151

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.smallChainsInclusion_injective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Injective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by sorry
