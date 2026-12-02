-- Prove2me | Theorems.hex_49.hex_0a.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_zero_fst
-- name    : SquareMaximality.ClosedWalk.position_reflectXAt_zero_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:34.380375+00:00
-- url     : https://prove2.me/theorems/490a3e17-ff0c-5b5f-9238-ed39947f895b
-- title:
--   Closed Walk: position reflect XAt zero fst
-- statement:
--   Full horizontal reflection negates every horizontal position.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L104-L107
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L104-L107

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_reflectXAt_zero_fst {n t : ℕ} (ω : Word n) :
    (position (reflectXAt 0 ω) t).1 = -(position ω t).1 := by sorry
