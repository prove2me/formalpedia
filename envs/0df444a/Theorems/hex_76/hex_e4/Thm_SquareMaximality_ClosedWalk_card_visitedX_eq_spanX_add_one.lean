-- Prove2me | Theorems.hex_76.hex_e4.Thm_SquareMaximality_ClosedWalk_card_visitedX_eq_spanX_add_one
-- name    : SquareMaximality.ClosedWalk.card_visitedX_eq_spanX_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:34:00.48068+00:00
-- url     : https://prove2.me/theorems/76e47586-d519-5ccc-97d9-825d5437a823
-- title:
--   Closed Walk: card visited X eq span X add one
-- statement:
--   The Closed Walk construction uses the card visited X eq span X add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L152-L159
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L152-L159

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_visitedX_eq_spanX_add_one {n : ℕ} (ω : Word n) :
    (visitedX ω).card = spanX ω + 1 := by sorry
