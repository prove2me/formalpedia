-- Prove2me | Theorems.hex_6a.hex_2d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ChartMapCollarRepresentation_combinedGlobalVector_represents
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.combinedGlobalVector_represents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:03.071664+00:00
-- url     : https://prove2.me/theorems/6a2deb46-aded-5736-a10f-ddb2084c0393
-- title:
--   Chart Map Collar Representation: combined Global Vector represents
-- statement:
--   Composition of represented vector assignments represents the same chart map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L145-L171
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L145-L171

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
variable {p N A B M L : Nat}
variable {hp : Nat.Prime p}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.combinedGlobalVector_represents
    {N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
    (K : ChartMap hp N)
    (VC : GlobalVertex hp C → Fin p → Real)
    (VD : GlobalVertex hp D → Fin p → Real)
    (hC : Represents C K VC) (hD : Represents D K VD) :
    Represents (combinedCells C D) K
      (combinedGlobalVector C D VC VD
        (seamCompatible C D K VC VD hC hD)) := by sorry
