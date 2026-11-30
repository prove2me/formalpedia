-- Prove2me | Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
-- name    : SphereOddDegree.smallChainsInclusion_f_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:13.812905+00:00
-- url     : https://prove2.me/theorems/5cd65975-0e97-539c-bfea-3ae2c9adaa62
-- title:
--   Sphere Odd Degree: small Chains Inclusion f apply
-- statement:
--   The inclusion is, degreewise, the natural inclusion of the submodule:
--   its underlying map sends `c` to its value `c.val`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L138-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean#L138-L141

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.smallChainsInclusion_f_apply
    {𝒰 : OpenCoverData X} (n : ℕ) (c : smallChainSubmodule R X 𝒰 n) :
    ((smallChainsInclusion R X 𝒰).f n).hom c = (c : singularChainGroup R X n) := by sorry

attribute [defeq] SphereOddDegree.smallChainsInclusion_f_apply
