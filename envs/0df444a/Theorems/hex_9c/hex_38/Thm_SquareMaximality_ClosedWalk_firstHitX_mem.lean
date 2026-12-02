-- Prove2me | Theorems.hex_9c.hex_38.Thm_SquareMaximality_ClosedWalk_firstHitX_mem
-- name    : SquareMaximality.ClosedWalk.firstHitX_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:20.951679+00:00
-- url     : https://prove2.me/theorems/9c388d3b-a363-50dc-a223-4b63f4cb8c7b
-- title:
--   Closed Walk: first Hit X mem
-- statement:
--   The Closed Walk construction uses the first Hit X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L41-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L41-L42

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHitX_mem {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    firstHitX ω k hk ∈ xHitTimes ω k := by sorry
