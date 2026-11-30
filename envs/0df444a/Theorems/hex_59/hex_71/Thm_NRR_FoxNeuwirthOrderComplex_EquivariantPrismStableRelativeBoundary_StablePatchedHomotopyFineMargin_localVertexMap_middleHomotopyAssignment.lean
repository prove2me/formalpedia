-- Prove2me | Theorems.hex_59.hex_71.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_localVertexMap_middleHomotopyAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.localVertexMap_middleHomotopyAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:34:55.099325+00:00
-- url     : https://prove2.me/theorems/5971ecc0-2fc4-54f5-ba67-4f722978f486
-- title:
--   Stable Patched Homotopy Fine Margin: local Vertex Map middle Homotopy Assignment
-- statement:
--   On every local relative middle-prism vertex, the sampled assignment is exactly the homotopy
--   value at the corresponding staircase-prism vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L117-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L117-L132

import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StablePatchedHomotopyBoundary
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open RelativeCollarMiddlePrism
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.localVertexMap_middleHomotopyAssignment
    (hp : Nat.Prime p) (N L : Nat)
    {G₀ G₁ : ZeroFreeMap hp} (K : ZeroFreeHomotopy hp G₀ G₁)
    (q : PrismCell hp N L) (i : Fin (p + 1)) :
    (localVertexMap hp (RelativeCollarMiddlePrism.cellSystem hp N L)
      (middleHomotopyAssignment hp N L K) q).value i =
      K.map (SubdivisionPrismCharts.vertex hp N L q i) := by sorry
