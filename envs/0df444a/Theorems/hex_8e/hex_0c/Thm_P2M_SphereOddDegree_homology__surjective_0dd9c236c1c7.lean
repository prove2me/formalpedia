-- Prove2me | Theorems.hex_8e.hex_0c.Thm_P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7
-- name    : P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:11.234921+00:00
-- url     : https://prove2.me/theorems/8e0cc745-ae3e-5743-93d3-9012f93a2b94
-- title:
--   P2 M Sphere Odd Degree homology  surjective 0dd9c236c1c7: P2 M Sphere Odd Degree homology  surjective 0dd9c236c1c7
-- statement:
--   Every degree-`n` homology class of a `ModuleCat`-valued chain complex is the
--   image of a cycle under the homology projection `homologyπ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologySurjectivity.lean#L28-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologySurjectivity.lean#L28-L31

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

theorem P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7 (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Function.Surjective (K.homologyπ n).hom := by sorry

alias «SphereOddDegree».«homologyπ_surjective» := P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7
