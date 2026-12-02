-- Prove2me | Theorems.hex_60.hex_1f.Thm_SquareMaximality_ClosedWalk_firstHitX_reflectXAt
-- name    : SquareMaximality.ClosedWalk.firstHitX_reflectXAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:37.559498+00:00
-- url     : https://prove2.me/theorems/601fcce2-6197-59d9-a273-787a021ddd73
-- title:
--   Closed Walk: first Hit X reflect XAt
-- statement:
--   The Closed Walk construction uses the first Hit X reflect XAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L71-L82
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L71-L82

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHitX_reflectXAt {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    let σ := firstHitX ω k hk
    let ω' := reflectXAt σ ω
    ∀ hk' : k ∈ visitedX ω', firstHitX ω' k hk' = σ := by sorry
