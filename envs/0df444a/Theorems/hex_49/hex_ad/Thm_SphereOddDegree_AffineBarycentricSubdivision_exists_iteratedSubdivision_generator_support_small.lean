-- Prove2me | Theorems.hex_49.hex_ad.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_generator_support_small
-- name    : SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_generator_support_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:42.577262+00:00
-- url     : https://prove2.me/theorems/49ad6ddd-dd01-586d-9f00-e817cffd1fc7
-- title:
--   Affine Barycentric Subdivision: exists iterated Subdivision generator support small
-- statement:
--   The Affine Barycentric Subdivision construction uses the exists iterated Subdivision generator support small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L254-L267
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L254-L267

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
variable {X : TopCat.{0}}

theorem SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_generator_support_small
    (n : ℕ) (σ : singularSimplices X n) (𝒰 : OpenCoverData X) :
    ∃ N : ℕ, ∀ ρs : Fin N → Equiv.Perm (Fin (n + 1)),
      IsSmallSimplex 𝒰 (affineSummandSimplex n N σ ρs) := by sorry
