-- Prove2me | Theorems.hex_9b.hex_b5.Thm_SquareMaximality_Dual_unitSquareNW_NE_adj
-- name    : SquareMaximality.Dual.unitSquareNW_NE_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:29.522064+00:00
-- url     : https://prove2.me/theorems/9bb523f4-3770-5305-963b-a6a220b67a9e
-- title:
--   Dual: unit Square NW NE adj
-- statement:
--   The Dual construction uses the unit Square NW NE adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L950-L963
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L950-L963

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareNW_NE_adj
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    G.Adj (unitSquareNWCornerVertex h) (unitSquareNECornerVertex h) := by sorry
