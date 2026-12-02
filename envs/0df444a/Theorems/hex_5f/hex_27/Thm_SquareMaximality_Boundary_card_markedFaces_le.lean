-- Prove2me | Theorems.hex_5f.hex_27.Thm_SquareMaximality_Boundary_card_markedFaces_le
-- name    : SquareMaximality.Boundary.card_markedFaces_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:30.492178+00:00
-- url     : https://prove2.me/theorems/5f274eea-8667-578a-bec0-b712544f838a
-- title:
--   Boundary: card marked Faces le
-- statement:
--   The anisotropic-window estimate specialized to the marked unit faces.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L128-L136
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L128-L136

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.card_markedFaces_le
    (R S : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hinj : SlidingWindowInjection R S 1 V) :
    (markedFaces R S V).card ≤
      V.card + horizontalInternalRunCount R S V +
        verticalInternalRunCount R S V := by sorry
