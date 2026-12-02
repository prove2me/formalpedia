-- Prove2me | Theorems.hex_da.hex_cc.Thm_SquareMaximality_ClosedWalk_oneEndpoint_reflectAt_of_bridge_of_hit
-- name    : SquareMaximality.ClosedWalk.oneEndpoint_reflectAt_of_bridge_of_hit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:48.957917+00:00
-- url     : https://prove2.me/theorems/dacc1e7f-dd8c-54ca-85dd-4e0c05913211
-- title:
--   Closed Walk: one Endpoint reflect At of bridge of hit
-- statement:
--   Reflecting a bridge at a visit to `k` produces endpoint `2k`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L83-L87
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L83-L87

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneEndpoint_reflectAt_of_bridge_of_hit {n σ : ℕ} {γ : OneWord n} {k : ℤ}
    (hσ : σ ≤ n) (hbridge : IsBridge γ) (hhit : onePosition γ σ = k) :
    oneEndpoint (reflectAt σ γ) = 2 * k := by sorry
