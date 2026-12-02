-- Prove2me | Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
-- name    : SquareMaximality.rectangle_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:50.243714+00:00
-- url     : https://prove2.me/theorems/c30265d8-3f65-54c1-a04c-2610a39c4a90
-- title:
--   Square Maximality: rectangle card
-- statement:
--   The Square Maximality construction uses the rectangle card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L19-L21
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L19-L21

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.rectangle_card (a b : ℤ) (r s : ℕ) :
    (rectangle a b r s).card = r * s := by sorry
