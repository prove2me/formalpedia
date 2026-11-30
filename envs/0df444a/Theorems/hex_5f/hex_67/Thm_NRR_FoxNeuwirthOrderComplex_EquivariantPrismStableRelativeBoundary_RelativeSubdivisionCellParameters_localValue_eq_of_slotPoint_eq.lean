-- Prove2me | Theorems.hex_5f.hex_67.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionCellParameters_localValue_eq_of_slotPoint_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.localValue_eq_of_slotPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:20.46349+00:00
-- url     : https://prove2.me/theorems/5f6760dd-bae5-5bd4-b822-201971720220
-- title:
--   Relative Subdivision Cell Parameters: local Value eq of slot Point eq
-- statement:
--   Values at geometrically equal local collar vertices agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L477-L482
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCellParameters.lean#L477-L482

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_24.hex_03.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCellParameters
import Theorems.hex_20.hex_a3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_localValue_eq_of_slotPoint_eq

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionCellParameters.localValue_eq_of_slotPoint_eq
    (a : Assignment hp B) {s t : VertexSlot hp B}
    (h : slotPoint hp B s = slotPoint hp B t) :
    vectorValue hp B a (sampleVertex hp B s) =
      vectorValue hp B a (sampleVertex hp B t) := by sorry
