-- Prove2me | Theorems.hex_ba.hex_77.Thm_SquareMaximality_Boundary_card_boundary_add_interiorComponents
-- name    : SquareMaximality.Boundary.card_boundary_add_interiorComponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:41.217908+00:00
-- url     : https://prove2.me/theorems/ba779b4e-507f-5ccc-b4e2-611d2601b0cb
-- title:
--   Boundary: card boundary add interior Components
-- statement:
--   Exact vacancy partition into the boundary-attached union and the indexed
--   interior components.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L123-L128
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L123-L128

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph

theorem SquareMaximality.Boundary.card_boundary_add_interiorComponents
    (R S : ℕ) (V : Finset LatticePoint) :
    (boundaryVacancies R S V).card +
        ∑ c : InteriorComponentIndex R S V,
          (interiorComponent R S V c).card = V.card := by sorry
