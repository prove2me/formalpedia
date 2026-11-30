-- Prove2me | Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:12.820915+00:00
-- url     : https://prove2.me/theorems/78ac7cd7-d3b8-5b64-8658-53619944f874
-- title:
--   Affine Barycentric Subdivision: affine Comp Map zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Comp Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L142-L143
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L142-L143

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero (n : ℕ) (ρs : Fin 0 → Equiv.Perm (Fin (n + 1))) :
    affineCompMap n 0 ρs = ContinuousMap.id _ := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
