-- Prove2me | Theorems.hex_da.hex_d8.Thm_SquareMaximality_Boundary_isBoundaryAttached_iff_of_reachable
-- name    : SquareMaximality.Boundary.isBoundaryAttached_iff_of_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:01.260385+00:00
-- url     : https://prove2.me/theorems/dad8f432-59a7-5d3a-9da2-c53cd3372194
-- title:
--   Boundary: is Boundary Attached iff of reachable
-- statement:
--   The Boundary construction uses the is Boundary Attached iff of reachable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L135-L141
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L135-L141

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.isBoundaryAttached_iff_of_reachable
    {R S : ℕ} {V : Finset LatticePoint}
    {p q : {z // z ∈ V}}
    (hpq : (kingGraph V).Reachable p q) :
    IsBoundaryAttached R S V p.1 ↔ IsBoundaryAttached R S V q.1 := by sorry
