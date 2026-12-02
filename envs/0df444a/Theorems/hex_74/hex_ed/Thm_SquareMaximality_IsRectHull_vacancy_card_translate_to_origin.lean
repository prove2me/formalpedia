-- Prove2me | Theorems.hex_74.hex_ed.Thm_SquareMaximality_IsRectHull_vacancy_card_translate_to_origin
-- name    : SquareMaximality.IsRectHull.vacancy_card_translate_to_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:41.992411+00:00
-- url     : https://prove2.me/theorems/74ed5277-5190-53a0-8f3a-b369b135c3cf
-- title:
--   Is Rect Hull: vacancy card translate to origin
-- statement:
--   Normalizing a hull preserves the number of lattice sites of the hull
--   that are absent from the set.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L100-L107
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L100-L107

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.vacancy_card_translate_to_origin
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    (rectangle 0 0 r s \ translateFinset (-a) (-b) S).card =
      (rectangle a b r s \ S).card := by sorry
