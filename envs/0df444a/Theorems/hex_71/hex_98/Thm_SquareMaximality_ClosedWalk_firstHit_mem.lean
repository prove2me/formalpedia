-- Prove2me | Theorems.hex_71.hex_98.Thm_SquareMaximality_ClosedWalk_firstHit_mem
-- name    : SquareMaximality.ClosedWalk.firstHit_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:47.077836+00:00
-- url     : https://prove2.me/theorems/7198f8eb-c654-57a7-bf26-8e707075a6cc
-- title:
--   Closed Walk: first Hit mem
-- statement:
--   The Closed Walk construction uses the first Hit mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L74-L76
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L74-L76

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_mem {n : ℕ} (γ : OneWord n) (k : ℤ) (hk : k ∈ oneVisited γ) :
    firstHit γ k hk ∈ hitTimes γ k := by sorry
