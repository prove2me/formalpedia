-- Prove2me | Theorems.hex_8a.hex_2e.Thm_SquareMaximality_Dual_kingAdjacent_of_rectanglePrimal_adj
-- name    : SquareMaximality.Dual.kingAdjacent_of_rectanglePrimal_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:21.023124+00:00
-- url     : https://prove2.me/theorems/8a2ea6bf-df3f-5345-814c-60d7e43e5e95
-- title:
--   Dual: king Adjacent of rectangle Primal adj
-- statement:
--   Nearest-neighbour primal adjacency is a king move after forgetting bounds.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L66-L88
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L66-L88

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.kingAdjacent_of_rectanglePrimal_adj
    {r s : ℕ} {p q : Fin r × Fin s}
    (hpq : (rectanglePrimal r s).toSimpleGraph.Adj p q) :
    Boundary.KingAdjacent (finPoint p) (finPoint q) := by sorry
