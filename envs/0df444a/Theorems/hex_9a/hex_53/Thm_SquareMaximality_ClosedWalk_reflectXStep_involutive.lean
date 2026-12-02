-- Prove2me | Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
-- name    : SquareMaximality.ClosedWalk.reflectXStep_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:39.040125+00:00
-- url     : https://prove2.me/theorems/9a53b965-a1d5-5d20-bb9a-6d364f000f72
-- title:
--   Closed Walk: reflect XStep involutive
-- statement:
--   The Closed Walk construction uses the reflect XStep involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L19-L21
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L19-L21

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.reflectXStep_involutive : Function.Involutive reflectXStep := by sorry
