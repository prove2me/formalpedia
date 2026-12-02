-- Prove2me | Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
-- name    : SquareMaximality.Boundary.mem_horizontalSection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:44.46943+00:00
-- url     : https://prove2.me/theorems/910a862c-ec05-5811-92f2-6b94e28d918c
-- title:
--   Boundary: mem horizontal Section
-- statement:
--   The Boundary construction uses the mem horizontal Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L87-L91
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L87-L91

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_horizontalSection {R S p : ℕ} {V : Finset LatticePoint}
    {x y : ℕ} :
    y ∈ horizontalSection R S p V x ↔
      y ≤ S ∧ x ∈ meetingWindowStarts R p (row R V y) := by sorry
