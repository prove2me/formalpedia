-- Prove2me | Theorems.hex_bc.hex_3c.Thm_SphereOddDegree_reindexChainMap_comp_singularChainMap
-- name    : SphereOddDegree.reindexChainMap_comp_singularChainMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:59.274895+00:00
-- url     : https://prove2.me/theorems/bc3c8812-1c5c-56f5-9f59-7326ac4f3a30
-- title:
--   Sphere Odd Degree: reindex Chain Map comp singular Chain Map
-- statement:
--   The Sphere Odd Degree construction uses the reindex Chain Map comp singular Chain Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubChainSubspaceBridge.lean#L108-L118
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubChainSubspaceBridge.lean#L108-L118

import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.reindexChainMap_comp_singularChainMap {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (g : singularSimplices Y n → singularSimplices X n)
    (hg : Function.LeftInverse g (pushSimplex f n)) :
    singularChainMap R f n ≫ reindexChainMap R n g = 𝟙 _ := by sorry
