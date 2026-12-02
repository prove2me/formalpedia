-- Prove2me | Theorems.hex_56.hex_fb.Thm_SquareMaximality_ClosedWalk_oneEndpoint_reflectAt
-- name    : SquareMaximality.ClosedWalk.oneEndpoint_reflectAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:39.638895+00:00
-- url     : https://prove2.me/theorems/56fb9239-e78d-5406-9218-461ade4d25b3
-- title:
--   Closed Walk: one Endpoint reflect At
-- statement:
--   The endpoint after reflection is `2 * position(σ) - endpoint`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L56-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L56-L80

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneEndpoint_reflectAt {n σ : ℕ} (γ : OneWord n) (hσ : σ ≤ n) :
    oneEndpoint (reflectAt σ γ) = 2 * onePosition γ σ - oneEndpoint γ := by sorry
