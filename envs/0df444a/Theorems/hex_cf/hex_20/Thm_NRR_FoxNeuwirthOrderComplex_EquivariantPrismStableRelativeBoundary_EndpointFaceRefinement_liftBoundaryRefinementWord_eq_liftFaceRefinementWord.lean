-- Prove2me | Theorems.hex_cf.hex_20.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointFaceRefinement_liftBoundaryRefinementWord_eq_liftFaceRefinementWord
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftBoundaryRefinementWord_eq_liftFaceRefinementWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:06.035455+00:00
-- url     : https://prove2.me/theorems/cf203d08-71f9-53a3-9d82-09099e24ba80
-- title:
--   Endpoint Face Refinement: lift Boundary Refinement Word eq lift Face Refinement Word
-- statement:
--   In successor dimensions, the generic boundary word is the canonical face-refinement word.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L234-L242
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L234-L242

import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftBoundaryRefinementWord_eq_liftFaceRefinementWord
    (n L : Nat) (j : Fin (n + 2))
    (eta : Fin L → Equiv.Perm (Fin (n + 1))) :
    liftBoundaryRefinementWord L j eta = liftFaceRefinementWord n L j eta := by sorry
