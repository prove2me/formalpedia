-- Prove2me | Theorems.hex_57.hex_41.Thm_SquareMaximality_ClosedWalk_firstHit_reflectAt
-- name    : SquareMaximality.ClosedWalk.firstHit_reflectAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:25:01.429692+00:00
-- url     : https://prove2.me/theorems/5741d811-381f-5b0a-853b-cad12d526043
-- title:
--   Closed Walk: first Hit reflect At
-- statement:
--   The first-hit time is unchanged by reflection at that time.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L108-L120
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L108-L120

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_reflectAt {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) :
    let σ := firstHit γ k hk
    let γ' := reflectAt σ γ
    ∀ hk' : k ∈ oneVisited γ', firstHit γ' k hk' = σ := by sorry
