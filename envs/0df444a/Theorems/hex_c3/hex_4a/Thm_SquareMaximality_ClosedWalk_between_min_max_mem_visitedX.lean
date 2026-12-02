-- Prove2me | Theorems.hex_c3.hex_4a.Thm_SquareMaximality_ClosedWalk_between_min_max_mem_visitedX
-- name    : SquareMaximality.ClosedWalk.between_min_max_mem_visitedX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:42.794984+00:00
-- url     : https://prove2.me/theorems/c34a5b59-4564-5056-b0f4-fcdfc96dfb67
-- title:
--   Closed Walk: between min max mem visited X
-- statement:
--   Every level between the minimum and maximum horizontal coordinates is visited.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L118-L139
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L118-L139

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.between_min_max_mem_visitedX {n : ℕ} (ω : Word n) (k : ℤ)
    (hlo : (visitedX ω).min' (visitedX_nonempty ω) ≤ k)
    (hhi : k ≤ (visitedX ω).max' (visitedX_nonempty ω)) : k ∈ visitedX ω := by sorry
