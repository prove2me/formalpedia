-- Prove2me | Theorems.hex_78.hex_9c.Thm_SquareMaximality_Boundary_exists_occupied_in_column
-- name    : SquareMaximality.Boundary.exists_occupied_in_column
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:39.118931+00:00
-- url     : https://prove2.me/theorems/789ccf9a-8e4a-5bfd-8ea5-1332a6700325
-- title:
--   Boundary: exists occupied in column
-- statement:
--   Every natural-coordinate column contains an occupied point when `A` is
--   connected and its displayed rectangle is the minimal hull.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L89-L111
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L89-L111

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.exists_occupied_in_column
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    {x : ℕ} (hx : x ≤ R) :
    ∃ y ≤ S, ofNatPoint (x, y) ∈ A := by sorry
