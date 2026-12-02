-- Prove2me | Theorems.hex_ad.hex_e3.Thm_SquareMaximality_ClosedWalk_position_firstHitX
-- name    : SquareMaximality.ClosedWalk.position_firstHitX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:20.678086+00:00
-- url     : https://prove2.me/theorems/ade354e7-8b69-56a2-9c7a-9fd9dc47316d
-- title:
--   Closed Walk: position first Hit X
-- statement:
--   The Closed Walk construction uses the position first Hit X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L47-L49
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L47-L49

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_firstHitX {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    (position ω (firstHitX ω k hk)).1 = k := by sorry
