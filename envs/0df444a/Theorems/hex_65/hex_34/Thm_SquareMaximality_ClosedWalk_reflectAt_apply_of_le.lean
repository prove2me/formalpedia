-- Prove2me | Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
-- name    : SquareMaximality.ClosedWalk.reflectAt_apply_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:45.007902+00:00
-- url     : https://prove2.me/theorems/653428bd-4161-5f52-a95c-81241693c354
-- title:
--   Closed Walk: reflect At apply of le
-- statement:
--   The Closed Walk construction uses the reflect At apply of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L27-L29
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L27-L29

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.reflectAt_apply_of_le {n σ : ℕ} (γ : OneWord n) (i : Fin n)
    (hi : σ ≤ i.1) : reflectAt σ γ i = !γ i := by sorry
