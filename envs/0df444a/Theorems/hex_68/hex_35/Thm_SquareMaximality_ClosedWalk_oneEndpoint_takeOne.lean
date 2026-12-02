-- Prove2me | Theorems.hex_68.hex_35.Thm_SquareMaximality_ClosedWalk_oneEndpoint_takeOne
-- name    : SquareMaximality.ClosedWalk.oneEndpoint_takeOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:08.682527+00:00
-- url     : https://prove2.me/theorems/6835b157-de10-56ee-af6a-9ae5a100498f
-- title:
--   Closed Walk: one Endpoint take One
-- statement:
--   The Closed Walk construction uses the one Endpoint take One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L33-L35
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L33-L35

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneEndpoint_takeOne {n t : ℕ} (γ : OneWord n) (ht : t ≤ n) :
    oneEndpoint (takeOne γ ht) = onePosition γ t := by sorry
