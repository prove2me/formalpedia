-- Prove2me | Theorems.hex_8d.hex_4d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleRefinedChartHomotopyPrism_exists_refinement_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.exists_refinement_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:51:01.747286+00:00
-- url     : https://prove2.me/theorems/8d4d1ad4-ddfa-56b7-8c4c-48165215f471
-- title:
--   Compatible Refined Chart Homotopy Prism: exists refinement oscillation
-- statement:
--   Sufficient prism refinement makes every chart-homotopy value oscillate by less than `eps` on
--   one refined prism cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleRefinedChartHomotopyPrism.lean#L271-L319
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleRefinedChartHomotopyPrism.lean#L271-L319

import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.exists_refinement_oscillation
    (hp : Nat.Prime p) {N : Nat} {K0 K1 : ChartMap hp N}
    (J : ChartHomotopy hp N K0 K1)
    {eps : Real} (heps : 0 < eps) :
    ∃ L : Nat, ∀ (q : PrismCell hp N L) (u v : StandardSimplex p),
      dist (refinedPrismValue hp J L q u)
        (refinedPrismValue hp J L q v) < eps := by sorry
