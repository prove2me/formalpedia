-- Prove2me | Theorems.hex_b1.hex_18.Thm_SquareMaximality_IsRectHull_isLatticeSquare_of_eq
-- name    : SquareMaximality.IsRectHull.isLatticeSquare_of_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:50.34156+00:00
-- url     : https://prove2.me/theorems/b118ede2-822d-5803-bc97-284c878f06cd
-- title:
--   Is Rect Hull: is Lattice Square of eq
-- statement:
--   Version of `IsRectHull.isLatticeSquare_of_card` with separately named
--   hull dimensions.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L71-L79
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L71-L79

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.isLatticeSquare_of_eq
    {S : Finset Point} {a b : ℤ} {r s n : ℕ}
    (hHull : IsRectHull S a b r s)
    (hr : r = n) (hs : s = n)
    (hcard : S.card = n ^ 2) :
    IsLatticeSquare S n := by sorry
