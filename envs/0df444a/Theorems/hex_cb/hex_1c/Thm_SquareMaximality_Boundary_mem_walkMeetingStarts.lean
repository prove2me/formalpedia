-- Prove2me | Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
-- name    : SquareMaximality.Boundary.mem_walkMeetingStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:32.429961+00:00
-- url     : https://prove2.me/theorems/cb1c61f5-3594-5105-9e4b-6c32df600960
-- title:
--   Boundary: mem walk Meeting Starts
-- statement:
--   The Boundary construction uses the mem walk Meeting Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L97-L104
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L97-L104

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

theorem SquareMaximality.Boundary.mem_walkMeetingStarts
    {n R S : ℕ} {V : Finset LatticePoint} {ω : Word n}
    {z : Σ _x : ℕ, ℕ} :
    z ∈ walkMeetingStarts R S V ω ↔
      z.1 + (spanX ω + 1) ≤ R ∧
      z.2 + (spanY ω + 1) ≤ S ∧
      (placedPartialSums ω z.1 z.2 ∩ markedFaces R S V).Nonempty := by sorry
