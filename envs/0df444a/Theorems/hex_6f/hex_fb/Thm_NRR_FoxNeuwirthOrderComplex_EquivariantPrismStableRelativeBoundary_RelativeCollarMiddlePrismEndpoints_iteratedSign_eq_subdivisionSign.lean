-- Prove2me | Theorems.hex_6f.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarMiddlePrismEndpoints_iteratedSign_eq_subdivisionSign
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints.iteratedSign_eq_subdivisionSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:13.186321+00:00
-- url     : https://prove2.me/theorems/6ffbbeb7-b5c6-59b5-857c-8736ec076ebe
-- title:
--   Relative Collar Middle Prism Endpoints: iterated Sign eq subdivision Sign
-- statement:
--   The transported generic iterated-subdivision sign is the Fox--Neuwirth subdivision sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpoints.lean#L82-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpoints.lean#L82-L87

import Definitions.hex_32.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismBoundary
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints
open ExplicitAffineRelativeCollar
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open EquivariantPrismVertexParameters
open RelativeCollarMiddlePrism
open RelativeCollarMiddlePrismBoundary
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpoints.iteratedSign_eq_subdivisionSign
    (hp : Nat.Prime p) (L : Nat) (eta : RefinementWord p L) :
    EquivariantPrismNonhorizontalCancellation.iteratedSign (n := p - 1) (ZMod p) L
        (endpointRefinementWord hp L eta) =
      subdivisionSign L eta := by sorry
