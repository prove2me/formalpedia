-- Prove2me | Theorems.hex_af.hex_74.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivisionExact_mixedCodimTwo_genericityValue_eq_zero_of_constantVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.mixedCodimTwo_genericityValue_eq_zero_of_constantVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:44.861579+00:00
-- url     : https://prove2.me/theorems/af74f16f-3fea-5f7a-8d01-13c4bdac4302
-- title:
--   Stable Collar Relative Subdivision Exact: mixed Codim Two genericity Value eq zero of constant Vertex
-- statement:
--   At a non-purely-horizontal face containing such a retained vertex, the corresponding old
--   `RelativeGenericityIndex` can never have nonzero `genericityValue`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L219-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L219-L236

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.mixedCodimTwo_genericityValue_eq_zero_of_constantVertex
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (q : C.Cell)
    (f : CodimTwoFace p)
    (hnonpure : ¬ IsPurelyHorizontalCodimTwo hp C q f)
    (c : Fin (p - 1))
    (hconstant : ∀ r : Fin (p - 1),
      vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        vectorValue hp C a
          (sampleVertex hp C (q, codimTwoVertex hp f c))
          (ReferenceAffineOrbitCount.lastLabel hp)) :
    genericityValue hp C a (Sum.inr ⟨(q, f), hnonpure⟩) = 0 := by sorry
