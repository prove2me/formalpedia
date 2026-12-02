-- Prove2me | Theorems.hex_c0.hex_26.Thm_SquareMaximality_Boundary_meetingRectangleWindowStarts_eq_geometric
-- name    : SquareMaximality.Boundary.meetingRectangleWindowStarts_eq_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:26.553672+00:00
-- url     : https://prove2.me/theorems/c0261bf2-8dca-52aa-ba87-d163cad76582
-- title:
--   Boundary: meeting Rectangle Window Starts eq geometric
-- statement:
--   The Boundary construction uses the meeting Rectangle Window Starts eq geometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L327-L344
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L327-L344

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.meetingRectangleWindowStarts_eq_geometric (R S p q : ℕ)
    (V : Finset LatticePoint) :
    meetingRectangleWindowStarts R S p q V =
      ((validWindowStarts R p).sigma fun _ => validWindowStarts S q).filter
        fun z => (rectangleWindow z.1 z.2 p q ∩ V).Nonempty := by sorry
