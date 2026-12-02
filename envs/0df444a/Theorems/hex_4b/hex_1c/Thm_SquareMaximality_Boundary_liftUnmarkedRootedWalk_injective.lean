-- Prove2me | Theorems.hex_4b.hex_1c.Thm_SquareMaximality_Boundary_liftUnmarkedRootedWalk_injective
-- name    : SquareMaximality.Boundary.liftUnmarkedRootedWalk_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:26.389797+00:00
-- url     : https://prove2.me/theorems/4b1c7f30-52f7-5d4d-baa4-c3105e3ddebd
-- title:
--   Boundary: lift Unmarked Rooted Walk injective
-- statement:
--   The Boundary construction uses the lift Unmarked Rooted Walk injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L873-L892
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L873-L892

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.liftUnmarkedRootedWalk_injective {R S n : ℕ}
    {V : Finset LatticePoint} :
    Function.Injective
      (liftUnmarkedRootedWalk : RootedFaceWalks (unmarkedFaces R S V) n →
        AllUnmarkedFaceWalks R S V n) := by sorry
