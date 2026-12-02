-- Prove2me | Theorems.hex_80.hex_8e.Thm_SquareMaximality_Boundary_kingAdjacent_irrefl
-- name    : SquareMaximality.Boundary.kingAdjacent_irrefl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:46.640126+00:00
-- url     : https://prove2.me/theorems/808ea725-31cd-53a6-984c-5e438119746c
-- title:
--   Boundary: king Adjacent irrefl
-- statement:
--   The Boundary construction uses the king Adjacent irrefl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L28-L31
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L28-L31

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.kingAdjacent_irrefl : Std.Irrefl KingAdjacent := by sorry
