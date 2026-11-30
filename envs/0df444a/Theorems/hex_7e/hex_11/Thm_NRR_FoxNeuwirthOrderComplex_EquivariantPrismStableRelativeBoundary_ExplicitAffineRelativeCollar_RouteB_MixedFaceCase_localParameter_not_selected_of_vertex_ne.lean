-- Prove2me | Theorems.hex_7e.hex_11.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_MixedFaceCase_localParameter_not_selected_of_vertex_ne
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.localParameter_not_selected_of_vertex_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:44:35.04957+00:00
-- url     : https://prove2.me/theorems/7e118a62-bc2c-56c9-a395-65680748d15e
-- title:
--   Mixed Face Case: local Parameter not selected of vertex ne
-- statement:
--   A local scalar site at another vertex of the same cell cannot belong to the
--   selected block.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCanonicalCoordinateSplit.lean#L125-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCanonicalCoordinateSplit.lean#L125-L141

import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Set
import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.localParameter_not_selected_of_vertex_ne
    (κ : MixedFaceCase hp C)
    (i : Fin (p + 1)) (hi : i ≠ κ.retained) (j : Fin p)
    (hmovable : ¬ IsFrozenParameter hp C (localParameter hp C κ.cell i j)) :
    ¬ κ.IsSelectedVectorParameter hp C
      (⟨localParameter hp C κ.cell i j, hmovable⟩ : MovableParameter hp C) := by sorry
