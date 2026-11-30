-- Prove2me | Theorems.hex_c7.hex_2e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_SelectedVectorCoordinateSplit_selectedParameter_ne_restParameter
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.SelectedVectorCoordinateSplit.selectedParameter_ne_restParameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:23.268949+00:00
-- url     : https://prove2.me/theorems/c72e83e2-c933-58b1-9599-38414abe160d
-- title:
--   Selected Vector Coordinate Split: selected Parameter ne rest Parameter
-- statement:
--   No selected parameter is a complementary parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCoordinateSplit.lean#L78-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCoordinateSplit.lean#L78-L83

import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
import Mathlib
import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
attribute [instance]
  SelectedVectorCoordinateSplit.instFintypeRest
  SelectedVectorCoordinateSplit.instDecidableEqRest
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.SelectedVectorCoordinateSplit

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.SelectedVectorCoordinateSplit.selectedParameter_ne_restParameter
    (S : SelectedVectorCoordinateSplit hp C) (j : Fin p) (r : S.Rest) :
    selectedParameter (hp := hp) (C := C) S j ≠ restParameter (hp := hp) (C := C) S r := by sorry
