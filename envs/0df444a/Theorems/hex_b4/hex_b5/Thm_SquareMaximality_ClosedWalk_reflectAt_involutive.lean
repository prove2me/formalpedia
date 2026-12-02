-- Prove2me | Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
-- name    : SquareMaximality.ClosedWalk.reflectAt_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:40.336017+00:00
-- url     : https://prove2.me/theorems/b4b5cd95-0c50-5389-b922-b74fc6410548
-- title:
--   Closed Walk: reflect At involutive
-- statement:
--   The Closed Walk construction uses the reflect At involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L31-L35
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L31-L35

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.reflectAt_involutive {n σ : ℕ} :
    Function.Involutive (reflectAt σ : OneWord n → OneWord n) := by sorry
