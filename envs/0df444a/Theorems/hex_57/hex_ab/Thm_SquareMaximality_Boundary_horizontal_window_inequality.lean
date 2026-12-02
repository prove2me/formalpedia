-- Prove2me | Theorems.hex_57.hex_ab.Thm_SquareMaximality_Boundary_horizontal_window_inequality
-- name    : SquareMaximality.Boundary.horizontal_window_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:16.422429+00:00
-- url     : https://prove2.me/theorems/57ab8b7c-d842-51c9-8393-4041d134448c
-- title:
--   Boundary: horizontal window inequality
-- statement:
--   Equation `horizontal-window`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L275-L295
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L275-L295

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.horizontal_window_inequality (R S p : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) (hp : p ≤ R) :
    (horizontalWindowStarts R S p V).card ≤
      V.card + p * horizontalInternalRunCount R S V := by sorry
