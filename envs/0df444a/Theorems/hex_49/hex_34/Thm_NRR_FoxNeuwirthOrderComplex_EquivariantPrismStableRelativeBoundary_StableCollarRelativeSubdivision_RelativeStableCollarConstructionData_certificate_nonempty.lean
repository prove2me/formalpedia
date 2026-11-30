-- Prove2me | Theorems.hex_49.hex_34.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivision_RelativeStableCollarConstructionData_certificate_nonempty
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeStableCollarConstructionData.certificate_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:26.367027+00:00
-- url     : https://prove2.me/theorems/4934a7c1-18ba-52a6-b542-fc55f562f85f
-- title:
--   Relative Stable Collar Construction Data: certificate nonempty
-- statement:
--   A geometric construction package yields a boundary-fixed generic collar certificate.  The
--   movable perturbation is chosen automatically, retains a positive compactness-derived norm margin, and cannot
--   change the horizontal positive-ray safety condition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L384-L416
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivision.lean#L384-L416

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
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeStableCollarConstructionData

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.RelativeStableCollarConstructionData.certificate_nonempty
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : RelativeStableCollarConstructionData hp H A₀ A₁) :
    Nonempty (ExplicitRelativeStableCollarCertificate hp H A₀ A₁) := by sorry
