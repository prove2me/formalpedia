-- Prove2me | Theorems.hex_8d.hex_09.Thm_SquareMaximality_Boundary_normalizedPartialSums_subset_box
-- name    : SquareMaximality.Boundary.normalizedPartialSums_subset_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:41.681803+00:00
-- url     : https://prove2.me/theorems/8d09f0aa-e5cd-5d47-a0c2-f2335d559b3c
-- title:
--   Boundary: normalized Partial Sums subset box
-- statement:
--   The Boundary construction uses the normalized Partial Sums subset box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L69-L75
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L69-L75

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

theorem SquareMaximality.Boundary.normalizedPartialSums_subset_box {n : ℕ} (ω : Word n) :
    normalizedPartialSums ω ⊆ rectangleWindow 0 0 (spanX ω) (spanY ω) := by sorry
