-- Prove2me | Theorems.hex_52.hex_c4.Thm_SquareMaximality_ClosedWalk_stepAt_reflectXAt_fst
-- name    : SquareMaximality.ClosedWalk.stepAt_reflectXAt_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:45.572679+00:00
-- url     : https://prove2.me/theorems/52c497bb-ac43-5ddf-8682-a1a1a362ad8c
-- title:
--   Closed Walk: step At reflect XAt fst
-- statement:
--   The Closed Walk construction uses the step At reflect XAt fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L44-L51
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L44-L51

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.stepAt_reflectXAt_fst {n σ j : ℕ} (ω : Word n) :
    (stepAt (reflectXAt σ ω) j).1 =
      if j < σ then (stepAt ω j).1 else -(stepAt ω j).1 := by sorry
