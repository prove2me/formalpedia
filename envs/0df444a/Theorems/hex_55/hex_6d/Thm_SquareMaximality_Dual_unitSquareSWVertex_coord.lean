-- Prove2me | Theorems.hex_55.hex_6d.Thm_SquareMaximality_Dual_unitSquareSWVertex_coord
-- name    : SquareMaximality.Dual.unitSquareSWVertex_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:17:59.809838+00:00
-- url     : https://prove2.me/theorems/556dd36f-30e6-51a7-9ca6-f68231b4fbb0
-- title:
--   Dual: unit Square SWVertex coord
-- statement:
--   The Dual construction uses the unit Square SWVertex coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L860-L866
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L860-L866

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareSWVertex_coord
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareSWVertex h) = z := by sorry
