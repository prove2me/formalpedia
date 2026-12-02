-- Prove2me | Theorems.hex_cd.hex_d3.Thm_SquareMaximality_ClosedWalk_between_min_max_mem_oneVisited
-- name    : SquareMaximality.ClosedWalk.between_min_max_mem_oneVisited
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:29:58.635304+00:00
-- url     : https://prove2.me/theorems/cdd36aac-4289-525a-b070-ab2849f13e6a
-- title:
--   Closed Walk: between min max mem one Visited
-- statement:
--   Every integer between the attained minimum and maximum is attained.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L46-L76
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L46-L76

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.between_min_max_mem_oneVisited {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hlo : (oneVisited γ).min' (oneVisited_nonempty γ) ≤ k)
    (hhi : k ≤ (oneVisited γ).max' (oneVisited_nonempty γ)) :
    k ∈ oneVisited γ := by sorry
