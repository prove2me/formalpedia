-- Prove2me | Theorems.hex_48.hex_d9.Thm_SquareMaximality_rectangle_sdiff_card_of_subset
-- name    : SquareMaximality.rectangle_sdiff_card_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:50.672396+00:00
-- url     : https://prove2.me/theorems/48d9dcc2-47e9-5c88-ac8b-0aafbc0c1638
-- title:
--   Square Maximality: rectangle sdiff card of subset
-- statement:
--   The number of points missing from a rectangle is its area minus the
--   number of points in the contained set.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L25-L29
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L25-L29

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.rectangle_sdiff_card_of_subset
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hS : S ⊆ rectangle a b r s) :
    (rectangle a b r s \ S).card = r * s - S.card := by sorry
