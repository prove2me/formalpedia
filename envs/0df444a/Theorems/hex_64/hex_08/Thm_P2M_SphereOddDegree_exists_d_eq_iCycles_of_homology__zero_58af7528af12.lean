-- Prove2me | Theorems.hex_64.hex_08.Thm_P2M_SphereOddDegree_exists_d_eq_iCycles_of_homology__zero_58af7528af12
-- name    : P2M_SphereOddDegree_exists_d_eq_iCycles_of_homology__zero_58af7528af12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:52.287313+00:00
-- url     : https://prove2.me/theorems/6408e2a9-4353-5662-b5f1-d9d7a1db540a
-- title:
--   P2 M Sphere Odd Degree exists d eq i Cycles of homology  zero 58af7528af12: P2 M Sphere Odd Degree exists d eq i Cycles of homology  zero 58af7528af12
-- statement:
--   The P2 M Sphere Odd Degree exists d eq i Cycles of homology  zero 58af7528af12 construction uses the P2 M Sphere Odd Degree exists d eq i Cycles of homology  zero 58af7528af12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L17-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L17-L41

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

theorem P2M_SphereOddDegree_exists_d_eq_iCycles_of_homology__zero_58af7528af12
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (W : K.cycles n)
    (h : (K.homologyπ n).hom W = 0) :
    ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = (K.iCycles n).hom W := by sorry

alias «SphereOddDegree».«exists_d_eq_iCycles_of_homologyπ_zero» := P2M_SphereOddDegree_exists_d_eq_iCycles_of_homology__zero_58af7528af12
