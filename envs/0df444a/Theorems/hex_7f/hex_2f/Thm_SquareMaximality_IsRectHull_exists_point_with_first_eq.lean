-- Prove2me | Theorems.hex_7f.hex_2f.Thm_SquareMaximality_IsRectHull_exists_point_with_first_eq
-- name    : SquareMaximality.IsRectHull.exists_point_with_first_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:04.771533+00:00
-- url     : https://prove2.me/theorems/7f2fa08b-3b7d-5d24-a70d-e4a5e2e0308f
-- title:
--   Is Rect Hull: exists point with first eq
-- statement:
--   Every column of a connected set occurs between the two extreme columns of
--   its minimal rectangular hull.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L73-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L73-L89

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.IsRectHull.exists_point_with_first_eq
    {S : Finset Point} {r s : ℕ}
    (hHull : IsRectHull S 0 0 r s)
    (hconn : (inducedGrid S).Connected)
    {x : ℤ} (hx0 : 0 ≤ x) (hxr : x < r) :
    ∃ p ∈ S, p.1 = x := by sorry
