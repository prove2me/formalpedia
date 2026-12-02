-- Prove2me | Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
-- name    : SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:38.804771+00:00
-- url     : https://prove2.me/theorems/cf230f1e-544a-5344-812c-00ad3922508e
-- title:
--   Closed Walk: reflect At apply of lt
-- statement:
--   The Closed Walk construction uses the reflect At apply of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L23-L25
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L23-L25

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.reflectAt_apply_of_lt {n σ : ℕ} (γ : OneWord n) (i : Fin n)
    (hi : i.1 < σ) : reflectAt σ γ i = γ i := by sorry
