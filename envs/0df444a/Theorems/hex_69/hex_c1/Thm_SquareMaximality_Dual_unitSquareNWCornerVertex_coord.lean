-- Prove2me | Theorems.hex_69.hex_c1.Thm_SquareMaximality_Dual_unitSquareNWCornerVertex_coord
-- name    : SquareMaximality.Dual.unitSquareNWCornerVertex_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:12.932683+00:00
-- url     : https://prove2.me/theorems/69c19eb8-1068-5d90-aadb-aaf363f346b0
-- title:
--   Dual: unit Square NWCorner Vertex coord
-- statement:
--   The Dual construction uses the unit Square NWCorner Vertex coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L896-L903
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L896-L903

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareNWCornerVertex_coord
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareNWCornerVertex h) = (z.1, z.2 + 1) := by sorry
