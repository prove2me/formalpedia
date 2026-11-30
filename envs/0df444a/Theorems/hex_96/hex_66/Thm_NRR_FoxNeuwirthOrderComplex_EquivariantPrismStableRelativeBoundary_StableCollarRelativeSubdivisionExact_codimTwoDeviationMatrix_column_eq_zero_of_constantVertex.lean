-- Prove2me | Theorems.hex_96.hex_66.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivisionExact_codimTwoDeviationMatrix_column_eq_zero_of_constantVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.codimTwoDeviationMatrix_column_eq_zero_of_constantVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:09.234155+00:00
-- url     : https://prove2.me/theorems/96660780-288e-5a06-83a4-00c15498c777
-- title:
--   Stable Collar Relative Subdivision Exact: codim Two Deviation Matrix column eq zero of constant Vertex
-- statement:
--   If one retained codimension-two vertex has all target coordinates equal, then the corresponding
--   column of the deviation matrix is identically zero.  Such a vertex is compatible with endpoint
--   stability when its common coordinate is negative, but it makes the full deviation determinant
--   condition impossible.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L175-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L175-L193

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.codimTwoDeviationMatrix_column_eq_zero_of_constantVertex
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (q : C.Cell)
    (f : CodimTwoFace p)
    (c : Fin (p - 1))
    (hconstant : ∀ r : Fin (p - 1),
      vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.lastLabel hp)) :
    ∀ r : Fin (p - 1),
      codimTwoDeviationMatrix hp C a q f r c = 0 := by sorry
