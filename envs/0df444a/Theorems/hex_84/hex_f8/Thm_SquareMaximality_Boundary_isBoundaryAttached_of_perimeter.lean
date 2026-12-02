-- Prove2me | Theorems.hex_84.hex_f8.Thm_SquareMaximality_Boundary_isBoundaryAttached_of_perimeter
-- name    : SquareMaximality.Boundary.isBoundaryAttached_of_perimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:00.268149+00:00
-- url     : https://prove2.me/theorems/84f8433b-59dd-5096-970d-add1a4d4fb65
-- title:
--   Boundary: is Boundary Attached of perimeter
-- statement:
--   A vacant perimeter point is boundary-attached by a zero-length path.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L119-L123
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L119-L123

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.isBoundaryAttached_of_perimeter
    {R S : ℕ} {V : Finset LatticePoint} {p : LatticePoint}
    (hpV : p ∈ V) (hp : IsPerimeter R S p) :
    IsBoundaryAttached R S V p := by sorry
