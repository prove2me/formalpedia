-- Prove2me | Theorems.hex_5a.hex_ac.Thm_SquareMaximality_ClosedWalk_firstHit_strict_minimal
-- name    : SquareMaximality.ClosedWalk.firstHit_strict_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:50.734392+00:00
-- url     : https://prove2.me/theorems/5aacd2f6-4b2e-597f-8a4a-211ef42e1e8f
-- title:
--   Closed Walk: first Hit strict minimal
-- statement:
--   The Closed Walk construction uses the first Hit strict minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L100-L105
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L100-L105

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_strict_minimal {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) {t : ℕ} (ht : t < firstHit γ k hk) :
    onePosition γ t ≠ k := by sorry
