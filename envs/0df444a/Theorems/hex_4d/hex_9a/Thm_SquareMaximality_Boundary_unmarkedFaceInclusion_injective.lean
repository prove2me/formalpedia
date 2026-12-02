-- Prove2me | Theorems.hex_4d.hex_9a.Thm_SquareMaximality_Boundary_unmarkedFaceInclusion_injective
-- name    : SquareMaximality.Boundary.unmarkedFaceInclusion_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:09.38742+00:00
-- url     : https://prove2.me/theorems/4d9a30e7-fc47-53f4-8aef-6bfb6600a185
-- title:
--   Boundary: unmarked Face Inclusion injective
-- statement:
--   The Boundary construction uses the unmarked Face Inclusion injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L867-L871
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L867-L871

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.unmarkedFaceInclusion_injective (R S : ℕ) (V : Finset LatticePoint) :
    Function.Injective (unmarkedFaceInclusion R S V) := by sorry
