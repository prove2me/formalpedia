-- Prove2me | Theorems.hex_aa.hex_92.Thm_SquareMaximality_Dual_vacancyDualEdges_union
-- name    : SquareMaximality.Dual.vacancyDualEdges_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:30:03.704897+00:00
-- url     : https://prove2.me/theorems/aa921df4-41dc-5ccb-9741-9a8d33636ab9
-- title:
--   Dual: vacancy Dual Edges union
-- statement:
--   The Dual construction uses the vacancy Dual Edges union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L138-L150
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L138-L150

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.vacancyDualEdges_union
    {r s : ℕ} (X Y : Finset (Fin r × Fin s)) :
    vacancyDualEdges (X ∪ Y) = vacancyDualEdges X ∪ vacancyDualEdges Y := by sorry
