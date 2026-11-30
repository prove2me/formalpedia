-- Prove2me | Theorems.hex_81.hex_1a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_sum_refinedVertexIndex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.sum_refinedVertexIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:30.524509+00:00
-- url     : https://prove2.me/theorems/811a57a4-929d-5513-935a-2376644357c0
-- title:
--   Explicit Affine Relative Collar: sum refined Vertex Index
-- statement:
--   Reindex a finite sum from refined simplex vertices to facet vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L302-L306
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L302-L306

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.sum_refinedVertexIndex
    (hp : Nat.Prime p) {R : Type} [AddCommMonoid R]
    (f : Fin (p - 1 + 1) → R) :
    (∑ i : Fin p, f (refinedVertexIndex hp i)) = ∑ j, f j := by sorry
