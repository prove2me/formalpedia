-- Prove2me | Theorems.hex_c8.hex_1a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionCellParameters_eval_relativeVariable
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.eval_relativeVariable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:03.942998+00:00
-- url     : https://prove2.me/theorems/c81abb3c-9f30-5277-a3b6-ceb20a5cf399
-- title:
--   Relative Subdivision Cell Parameters: eval relative Variable
-- statement:
--   The Relative Subdivision Cell Parameters construction uses the eval relative Variable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L418-L425
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L418-L425

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_24.hex_03.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCellParameters
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open EquivariantPrismVertexParameters
open StableCollarRelativeSubdivision
variable {p : Nat}
variable (hp : Nat.Prime p) {n : Nat}
variable (B : RelativeSubdivisionBoundary (ZMod p) (RelativeCylinder p) n)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.eval_relativeVariable
    (base : Assignment hp B) (move : MovableParameter hp B → Real)
    (q : Parameter hp B) :
    MvPolynomial.eval move (relativeVariable hp B base q) =
      replaceMovable hp B base move q := by sorry
