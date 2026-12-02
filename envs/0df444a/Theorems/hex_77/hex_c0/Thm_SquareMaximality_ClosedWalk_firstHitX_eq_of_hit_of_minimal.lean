-- Prove2me | Theorems.hex_77.hex_c0.Thm_SquareMaximality_ClosedWalk_firstHitX_eq_of_hit_of_minimal
-- name    : SquareMaximality.ClosedWalk.firstHitX_eq_of_hit_of_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:28.839087+00:00
-- url     : https://prove2.me/theorems/77c045f3-4485-5a60-bb7a-96ab4d811c26
-- title:
--   Closed Walk: first Hit X eq of hit of minimal
-- statement:
--   The Closed Walk construction uses the first Hit X eq of hit of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L62-L69
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L62-L69

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHitX_eq_of_hit_of_minimal {n σ : ℕ} (ω : Word n) (k : ℤ)
    (hk : k ∈ visitedX ω) (hσ : σ ≤ n) (hhit : (position ω σ).1 = k)
    (hmin : ∀ t < σ, (position ω t).1 ≠ k) : firstHitX ω k hk = σ := by sorry
