-- Prove2me | Theorems.hex_6c.hex_44.Thm_SquareMaximality_Boundary_isBoundaryAttached_of_reachable
-- name    : SquareMaximality.Boundary.isBoundaryAttached_of_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:15.54168+00:00
-- url     : https://prove2.me/theorems/6c44123c-7075-53ea-8386-882466eb97fb
-- title:
--   Boundary: is Boundary Attached of reachable
-- statement:
--   Boundary attachment is constant along king-reachability classes.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L126-L133
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L126-L133

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.isBoundaryAttached_of_reachable
    {R S : ℕ} {V : Finset LatticePoint}
    {p q : {z // z ∈ V}}
    (hp : IsBoundaryAttached R S V p.1)
    (hpq : (kingGraph V).Reachable p q) :
    IsBoundaryAttached R S V q.1 := by sorry
