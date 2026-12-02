-- Prove2me | Theorems.hex_6a.hex_43.Thm_SquareMaximality_Boundary_mem_meetingRectangleWindowStarts
-- name    : SquareMaximality.Boundary.mem_meetingRectangleWindowStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:16.72792+00:00
-- url     : https://prove2.me/theorems/6a43dc56-c566-5727-94e7-9b65a9e47ea3
-- title:
--   Boundary: mem meeting Rectangle Window Starts
-- statement:
--   The Boundary construction uses the mem meeting Rectangle Window Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L307-L325
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L307-L325

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_meetingRectangleWindowStarts {R S p q : ℕ} {V : Finset LatticePoint}
    {z : Σ _x : ℕ, ℕ} :
    z ∈ meetingRectangleWindowStarts R S p q V ↔
      z.1 + p ≤ R ∧ z.2 + q ≤ S ∧
        ∃ w ∈ V,
          z.1 ≤ w.1 ∧ w.1 ≤ z.1 + p ∧
          z.2 ≤ w.2 ∧ w.2 ≤ z.2 + q := by sorry
