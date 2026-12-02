-- Prove2me | Theorems.hex_b9.hex_29.Thm_SquareMaximality_Dual_unitSquareSW_NW_adj
-- name    : SquareMaximality.Dual.unitSquareSW_NW_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:24.644159+00:00
-- url     : https://prove2.me/theorems/b929bc8b-6c8e-53da-ba8f-37d3308ff88e
-- title:
--   Dual: unit Square SW NW adj
-- statement:
--   The Dual construction uses the unit Square SW NW adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L935-L948
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L935-L948

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareSW_NW_adj
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    G.Adj (unitSquareSWVertex h) (unitSquareNWCornerVertex h) := by sorry
