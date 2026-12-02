-- Prove2me | Theorems.hex_91.hex_1c.Thm_SquareMaximality_Boundary_card_interiorComponents
-- name    : SquareMaximality.Boundary.card_interiorComponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:16.843663+00:00
-- url     : https://prove2.me/theorems/911caeab-4514-55c9-831a-34a9c53134c5
-- title:
--   Boundary: card interior Components
-- statement:
--   The Boundary construction uses the card interior Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L112-L119
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L112-L119

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph

theorem SquareMaximality.Boundary.card_interiorComponents (R S : ℕ) (V : Finset LatticePoint) :
    ∑ c : InteriorComponentIndex R S V, (interiorComponent R S V c).card =
      (interiorVacancies R S V).card := by sorry
