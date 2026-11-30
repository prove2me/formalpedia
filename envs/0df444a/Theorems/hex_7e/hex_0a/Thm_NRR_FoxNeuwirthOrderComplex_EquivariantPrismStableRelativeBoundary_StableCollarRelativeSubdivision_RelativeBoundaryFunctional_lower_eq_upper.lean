-- Prove2me | Theorems.hex_7e.hex_0a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivision_RelativeBoundaryFunctional_lower_eq_upper
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeBoundaryFunctional.lower_eq_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:35.853728+00:00
-- url     : https://prove2.me/theorems/7e0aef8f-f9be-5100-9e94-d1536b68a271
-- title:
--   Relative Boundary Functional: lower eq upper
-- statement:
--   Relative finite Stokes: a boundary functional vanishing on the collar boundary takes the same
--   value on the independently subdivided lower and upper chains.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L169-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L169-L175

import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
set_option autoImplicit true
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision
open EquivariantCoordinateHomotopy
open RefinedAffineMap
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeBoundaryFunctional
variable {R : Type} [CommRing R] {X : TopCat.{0}} {n : Nat}
variable {B : RelativeSubdivisionBoundary R X n}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeBoundaryFunctional.lower_eq_upper (W : RelativeBoundaryFunctional B) :
    W.weight B.lowerChain = W.weight B.upperChain := by sorry
