-- Prove2me | Theorems.hex_9a.hex_8b.Thm_SquareMaximality_Dual_eq_or_rectanglePrimal_adj_of_incident
-- name    : SquareMaximality.Dual.eq_or_rectanglePrimal_adj_of_incident
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:25.430942+00:00
-- url     : https://prove2.me/theorems/9a8b664c-6b7a-59a8-aa6b-d1c317b5e231
-- title:
--   Dual: eq or rectangle Primal adj of incident
-- statement:
--   Two vertices incident with one rectangular edge are equal or adjacent.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L91-L111
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L91-L111

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.eq_or_rectanglePrimal_adj_of_incident
    {r s : ℕ} {p q : Fin r × Fin s} {e : RectangleEdge r s}
    (hp : PrimalIncident p e) (hq : PrimalIncident q e) :
    p = q ∨ (rectanglePrimal r s).toSimpleGraph.Adj p q := by sorry
