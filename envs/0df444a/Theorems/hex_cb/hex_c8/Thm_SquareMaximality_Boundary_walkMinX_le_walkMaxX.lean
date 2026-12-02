-- Prove2me | Theorems.hex_cb.hex_c8.Thm_SquareMaximality_Boundary_walkMinX_le_walkMaxX
-- name    : SquareMaximality.Boundary.walkMinX_le_walkMaxX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:38.707344+00:00
-- url     : https://prove2.me/theorems/cbc8f2ca-3a97-53c5-815c-e6c8c05422ba
-- title:
--   Boundary: walk Min X le walk Max X
-- statement:
--   The Boundary construction uses the walk Min X le walk Max X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L34-L35
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L34-L35

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk

theorem SquareMaximality.Boundary.walkMinX_le_walkMaxX {n : ℕ} (ω : Word n) : walkMinX ω ≤ walkMaxX ω := by sorry
