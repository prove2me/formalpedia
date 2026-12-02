-- Prove2me | Theorems.hex_b9.hex_9f.Thm_SquareMaximality_Boundary_card_horizontalWindowStartsByColumn
-- name    : SquareMaximality.Boundary.card_horizontalWindowStartsByColumn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:59.588126+00:00
-- url     : https://prove2.me/theorems/b99f1373-19eb-5cfe-8079-819eb375a40d
-- title:
--   Boundary: card horizontal Window Starts By Column
-- statement:
--   The Boundary construction uses the card horizontal Window Starts By Column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L103-L124
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L103-L124

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.card_horizontalWindowStartsByColumn (R S p : ℕ) (V : Finset LatticePoint) :
    (horizontalWindowStartsByColumn R S p V).card =
      (horizontalWindowStarts R S p V).card := by sorry
