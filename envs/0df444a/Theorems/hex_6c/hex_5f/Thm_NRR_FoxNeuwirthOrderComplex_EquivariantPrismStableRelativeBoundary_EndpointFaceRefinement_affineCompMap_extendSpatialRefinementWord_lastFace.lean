-- Prove2me | Theorems.hex_6c.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointFaceRefinement_affineCompMap_extendSpatialRefinementWord_lastFace
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.affineCompMap_extendSpatialRefinementWord_lastFace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:45.740454+00:00
-- url     : https://prove2.me/theorems/6c5fb742-d033-50b5-8288-c879c8ed4e94
-- title:
--   Endpoint Face Refinement: affine Comp Map extend Spatial Refinement Word last Face
-- statement:
--   Iterated block extension carries the final facet of the refined ambient simplex to the
--   corresponding iterated refinement of the final boundary face.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L81-L114
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L81-L114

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.affineCompMap_extendSpatialRefinementWord_lastFace
    (n L : Nat) (eta : Fin L → Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    affineCompMap (n + 1) L (extendSpatialRefinementWord L eta)
        (cofacePoint n (Fin.last (n + 1)) x) =
      cofacePoint n (Fin.last (n + 1)) (affineCompMap n L eta x) := by sorry
