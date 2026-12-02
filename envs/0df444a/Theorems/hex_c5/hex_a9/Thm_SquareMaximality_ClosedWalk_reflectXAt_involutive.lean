-- Prove2me | Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
-- name    : SquareMaximality.ClosedWalk.reflectXAt_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:40.606868+00:00
-- url     : https://prove2.me/theorems/c5a98798-ab76-5b07-8f1d-9334b663893d
-- title:
--   Closed Walk: reflect XAt involutive
-- statement:
--   The Closed Walk construction uses the reflect XAt involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L35-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L35-L42

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.reflectXAt_involutive {n σ : ℕ} :
    Function.Involutive (reflectXAt σ : Word n → Word n) := by sorry
