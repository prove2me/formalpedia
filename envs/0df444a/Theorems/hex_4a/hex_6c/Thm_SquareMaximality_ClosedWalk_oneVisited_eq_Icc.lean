-- Prove2me | Theorems.hex_4a.hex_6c.Thm_SquareMaximality_ClosedWalk_oneVisited_eq_Icc
-- name    : SquareMaximality.ClosedWalk.oneVisited_eq_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:29:58.251678+00:00
-- url     : https://prove2.me/theorems/4a6ca894-5d0e-5575-997d-e56cd65d197b
-- title:
--   Closed Walk: one Visited eq Icc
-- statement:
--   The set of visited levels is exactly the integer interval from minimum to maximum.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L79-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L79-L89

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneVisited_eq_Icc {n : ℕ} (γ : OneWord n) :
    oneVisited γ = Finset.Icc
      ((oneVisited γ).min' (oneVisited_nonempty γ))
      ((oneVisited γ).max' (oneVisited_nonempty γ)) := by sorry
