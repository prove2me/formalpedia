-- Prove2me | Theorems.hex_8f.hex_04.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_facetDeterminant_eq_refinedDeterminant
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.facetDeterminant_eq_refinedDeterminant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:04.755483+00:00
-- url     : https://prove2.me/theorems/8f04f974-0f8b-5198-8b96-756a28a5c334
-- title:
--   Explicit Affine Relative Collar: facet Determinant eq refined Determinant
-- statement:
--   Matching ordered vertex values identify the affine facet determinant with the determinant of
--    the corresponding refined Fox--Neuwirth top cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L310-L337
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L310-L337

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.facetDeterminant_eq_refinedDeterminant
    (hp : Nat.Prime p)
    (V : VertexMap p) (k : Fin (p + 1))
    (N : Nat) (F : RefinedAffineMap.ContinuousCoordinateMap p)
    (q : RefinedAffineMap.TopCell hp N)
    (hvertex : ∀ i : Fin p,
      facetValue V k i = RefinedAffineMap.vertexValue hp N F q
        (refinedVertexIndex hp i)) :
    facetDeterminant hp V k = RefinedAffineMap.determinant hp N F q := by sorry
